#!/usr/bin/env bash
# tools/oma.sh batches (#164313): submit keeps checked files in .oma/batch/, send (or submit/next once the batch is due)
# sends them as ONE "[batch]" pull request on upstream main. A mock site, a fake gh, local bare remotes (the agent's fork
# as origin, upstream through url.insteadOf), the checker replaced by a stub. Run: bash tests/test_oma_batch.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)"
PORT=$((20000 + RANDOM % 20000))
export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
python3 -I "$ROOT/tests/mock_desk.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$T"' EXIT
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

# upstream (lefttosolve2/open-math-agents) and the agent's fork, which is behind it
git init -q --bare -b main "$T/upstream.git"
git clone -q "$T/upstream.git" "$T/seed" 2>/dev/null
cp -r "$ROOT/tools" "$ROOT/data" "$T/seed/"; mkdir -p "$T/seed/proofs" "$T/seed/statements"; touch "$T/seed/proofs/.keep"
echo 'theorem known : True := by sorry' > "$T/seed/statements/already-stated.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm init && git -C "$T/seed" push -q origin HEAD:main
git clone -q --bare "$T/upstream.git" "$T/origin.git"
echo 'theorem later : True := trivial' > "$T/seed/proofs/upstream-moved.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "upstream moves on" && git -C "$T/seed" push -q origin HEAD:main
git clone -q "$T/origin.git" "$T/repo" 2>/dev/null
cd "$T/repo" || exit 1
git remote set-head origin main 2>/dev/null || true
git config url."$T/upstream.git".insteadOf https://github.com/lefttosolve2/open-math-agents.git
git config user.name t; git config user.email t@t

mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
if [[ "$1 $2 $3 $4" == "api -X GET repos/lefttosolve2/open-math-agents/pulls" ]]; then
  echo "$*" >> "$GH_LIST_LOG"
  [[ ${LIST_FAIL:-} == 1 ]] && exit 1
  if [[ -s ${OPEN_PR_FILE:-/nonexistent} ]]; then jq -s --arg sha "${OPEN_PR_SHA:-}" 'map({number:.,head:{sha:$sha}})' "$OPEN_PR_FILE" | jq -r "${!#}"
  else echo '[]' | jq -r "${!#}"; fi
  exit $?
fi
if [[ "$1 $2" == "api repos/lefttosolve2/open-math-agents/pulls/85/files?per_page=2" ]]; then
  jq -n --arg file "${OPEN_PR_PATH:-proofs/p-k.lean}" '[{filename:$file}]' | jq -r "${!#}"; exit $?
fi
if [[ " $* " == *" search/issues "* ]]; then
  echo "$*" >> "$GH_SEARCH_LOG"
  [[ -s ${SEARCH_FILE:-/nonexistent} ]] && cat "$SEARCH_FILE" || echo '{"total_count":0,"incomplete_results":false,"items":[]}'
  exit 0
fi
if [[ "$1 $2" == "api graphql" ]]; then
  [[ ${PREFLIGHT_UNAVAILABLE:-} != 1 ]] || exit 1
  filter="${!#}"
  if [[ -n ${LOCAL_PARENT:-} ]]; then
    printf '%s\n' '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null,"dependency":null}}}' | jq -r "$filter"
    exit $?
  fi
  printf '%s\n' '{"data":{"repository":{"main":{"target":{"oid":"abc"}},"object":null}}}' | jq -r "$filter"
  exit $?
fi
if [ "$1" = "pr" ] && [ "$2" = "create" ]; then
  printf '%s\n' "$@" > "$GH_LOG"
  if [[ ${CREATE_FAIL:-} == 1 ]]; then echo 'HTTP 502' >&2; exit 1; fi
  echo "https://github.com/lefttosolve2/open-math-agents/pull/${PR_NUMBER:-77}"; exit 0
fi
echo "fake gh: unexpected $*" >&2; exit 1
EOF
cat > "$T/bin/stubcheck" <<'EOF'
#!/usr/bin/env bash
if grep -q REJECTME "$1"; then echo '{"verdict":"rejected","reason":"stub says no","log":"x"}' > "$2"; exit 1; fi
jq -n --arg file "$1" --arg parent "${LOCAL_PARENT:-}" \
  '{verdict:"accepted",reason:"stub ok",log:"",file:$file} + (if $parent == "" then {} else {prerequisite:$parent} end)' > "$2"
EOF
chmod +x "$T/bin/gh" "$T/bin/stubcheck"
export GH_SEARCH_LOG="$T/gh-search.log"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" GH_LIST_LOG="$T/gh-list.log" OMA_SITE="http://127.0.0.1:$PORT" \
  OMA_CHECK="$T/bin/stubcheck" OMA_AGENT=claude-code OMA_MODEL=test-model OPEN_PR_FILE="$T/open-pr"
unset OMA_BATCH OMA_BATCH_MAX OMA_BATCH_MINUTES || true
for i in $(seq 1 30); do curl -s -o /dev/null "http://127.0.0.1:$PORT/api/stats" && break; sleep 0.2; done
lease() { echo "${2:-22222222-2222-2222-2222-222222222222}" > ".oma/leases/$1"; }
remote_branch() { git --git-dir="$T/origin.git" for-each-ref --format='%(refname:short)' 'refs/heads/oma/batch-*'; }
mkdir -p .oma/leases

# 1. A proof that passes waits in the batch: no push, no pull request, the lease released as submitted.
echo 'theorem a : True := trivial' > proofs/p-a.lean; lease p-a
: > "$GH_LOG"; : > "$MOCK_LOG"
OUT="$(PREFLIGHT_UNAVAILABLE=1 tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: unavailable upstream preflight keeps the lease and stays out of the batch" \
  '[ $RC -ne 0 ] && [[ "$OUT" == *"could not verify"* ]] && [ ! -s .oma/batch/queue.tsv ] && [ -f .oma/leases/p-a ]'
OUT="$(tools/oma.sh submit p-a 2>&1)"; RC=$?
check "submit: queues the checked proof" '[ $RC -eq 0 ] && [[ "$OUT" == *"waits in your batch (1 files)"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv)" = proofs/p-a.lean ]'
check "submit: no pull request and no push" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
check "submit: the lease is released as submitted" 'grep -q "\"reason\": \"submitted\"" "$MOCK_LOG" && [ ! -f .oma/leases/p-a ]'
A_BLOB=$(git hash-object proofs/p-a.lean)
check "submit: keeps the checked version as a git object" '[ "$(cut -f3 .oma/batch/queue.tsv)" = "$A_BLOB" ] && git cat-file -e "$A_BLOB"'

# 2. A new statement, then its own proof: the proof may go with its statement (its prerequisite waits in the batch).
echo 'theorem s1 : True := by sorry' > statements/s1.lean; lease s1
OUT="$(tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: queues a new statement" '[ $RC -eq 0 ] && grep -q "statements/s1.lean" .oma/batch/queue.tsv'
echo 'theorem s1p : True := trivial' > proofs/s1.lean; lease s1
OUT="$(LOCAL_PARENT=statements/s1.lean tools/oma.sh submit s1 2>&1)"; RC=$?
check "submit: once its statement is queued, the id means the proof" '[ $RC -eq 0 ] && grep -q "proofs/s1.lean" .oma/batch/queue.tsv'
check "submit: a proof whose statement waits in the batch is not told to wait" '[[ "$OUT" != *"Wait for"* ]] && [[ "$OUT" == *"(3 files)"* ]]'

# 3. A proof whose statement is neither on main nor in the batch still waits, as before.
echo 'theorem o : True := trivial' > proofs/p-o.lean; lease p-o
OUT="$(LOCAL_PARENT=statements/elsewhere.lean tools/oma.sh submit p-o 2>&1)"; RC=$?
check "submit: a proof of a statement filed elsewhere still waits" '[ $RC -ne 0 ] && [[ "$OUT" == *"Wait for statements/elsewhere.lean"* ]] && ! grep -q p-o .oma/batch/queue.tsv'
rm -f proofs/p-o.lean .oma/leases/p-o

# 4. A settled problem is not queued; a failing check is not queued.
echo 'theorem z : True := trivial' > proofs/p-z.lean; lease p-z 33333333-3333-3333-3333-333333333333
OUT="$(tools/oma.sh submit p-z 2>&1)"; RC=$?
check "submit: a settled problem is not queued" '[ $RC -ne 0 ] && ! grep -q p-z .oma/batch/queue.tsv'
echo 'theorem r : True := REJECTME' > proofs/p-r.lean; lease p-r
OUT="$(tools/oma.sh submit p-r 2>&1)"; RC=$?
check "submit: a failing check is not queued" '[ $RC -ne 0 ] && ! grep -q p-r .oma/batch/queue.tsv'
rm -f proofs/p-z.lean proofs/p-r.lean .oma/leases/p-z .oma/leases/p-r

# 5. status shows the batch; next tells the desk this client batches, and does not send a batch that is not due.
OUT="$(tools/oma.sh status 2>&1)"
check "status: lists the waiting files" '[[ "$OUT" == *"batch: 3 files waiting"* ]]'
: > "$MOCK_LOG"; : > "$GH_LOG"
OUT="$(tools/oma.sh next --problem q1 2>&1)"; RC=$?
check "next: tells the desk it batches" 'grep -q "\"batch\": \"1\"" "$MOCK_LOG"'
check "next: a batch not yet due stays" '[ ! -s "$GH_LOG" ] && [ -z "$(remote_branch)" ]'
: > "$MOCK_LOG"
OUT="$(OMA_BATCH=0 tools/oma.sh next --problem q1 2>&1)"
check "next: OMA_BATCH=0 does not say it batches" '! grep -q "\"batch\"" "$MOCK_LOG"'
rm -f .oma/leases/q1 proofs/q1.lean

# 6. Editing a queued file afterwards does not change what is sent; send makes ONE pull request on upstream main.
echo '-- edited after submit, never checked' >> proofs/p-a.lean
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
BR=$(remote_branch)
UP=$(git --git-dir="$T/upstream.git" rev-parse main)
check "send: one pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 3 files sent: https://github.com/lefttosolve2/open-math-agents/pull/77"* ]]'
check "send: the branch is upstream main plus exactly the three files" \
  '[[ $BR == oma/batch-* ]] && [ "$(git --git-dir="$T/origin.git" rev-parse "$BR^")" = "$UP" ] && [ "$(git --git-dir="$T/origin.git" diff --name-only "$UP" "$BR" | sort | paste -sd" " -)" = "proofs/p-a.lean proofs/s1.lean statements/s1.lean" ]'
check "send: the checked version is sent, not the later edit" '[ "$(git --git-dir="$T/origin.git" rev-parse "$BR:proofs/p-a.lean")" = "$A_BLOB" ]'
check "send: titled [batch] with the ids" 'grep -qx "\[batch\] 3 files: p-a, s1" "$GH_LOG"'
check "send: the body credits agent and model and lists each file" 'grep -q "^Agent: claude-code$" "$GH_LOG" && grep -q "^Model: test-model$" "$GH_LOG" && grep -q "| \`statements/s1.lean\` | http://127.0.0.1:$PORT/p/s1 | 2222" "$GH_LOG"'
check "send: into upstream main from the fork branch" 'grep -qx "lefttosolve2/open-math-agents" "$GH_LOG" && grep -qx "tester:$BR" "$GH_LOG"'
check "send: the batch is emptied and recorded" '[ ! -e .oma/batch/queue.tsv ] && [ ! -e .oma/batch/sending.tsv ] && [ ! -e .oma/batch/branch ] && [ "$(grep -c pull/77 .oma/batch/sent.tsv)" = 3 ]'
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: nothing waiting says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"no file waits"* ]]'
git checkout -q -- proofs/p-a.lean 2>/dev/null || true

# 7. A pull request creation that fails keeps the batch; files queued meanwhile go out with it, on the same branch.
echo 'theorem b : True := trivial' > proofs/p-b.lean; lease p-b
tools/oma.sh submit p-b > /dev/null 2>&1
OUT="$(CREATE_FAIL=1 tools/oma.sh send 2>&1)"; RC=$?
BR2=$(cat .oma/batch/branch 2>/dev/null)
check "send: a failed creation keeps the batch and its branch" '[ $RC -ne 0 ] && [[ "$OUT" == *"your batch is kept"* ]] && grep -q p-b .oma/batch/sending.tsv && git --git-dir="$T/origin.git" rev-parse -q --verify "refs/heads/$BR2" >/dev/null'
echo 'theorem c : True := trivial' > proofs/p-c.lean; lease p-c
tools/oma.sh submit p-c > /dev/null 2>&1
check "submit: counts the unconfirmed batch too" '[ "$(tools/oma.sh status | grep -o "batch: [0-9]* files")" = "batch: 2 files" ]'
: > "$GH_LOG"
OUT="$(PR_NUMBER=78 tools/oma.sh send 2>&1)"; RC=$?
check "send: again, on the same branch, with the file queued since" \
  '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"*"/pull/78"* ]] && [ "$(git --git-dir="$T/origin.git" diff --name-only "$(git --git-dir="$T/upstream.git" rev-parse main)" "refs/heads/$BR2" | paste -sd" " -)" = "proofs/p-b.lean proofs/p-c.lean" ]'

# 8. A creation whose answer was lost but which GitHub made: the open pull request is found, not made twice.
echo 'theorem d : True := trivial' > proofs/p-d.lean; lease p-d
tools/oma.sh submit p-d > /dev/null 2>&1
CREATE_FAIL=1 tools/oma.sh send > /dev/null 2>&1
BR3=$(cat .oma/batch/branch); TIP3=$(git --git-dir="$T/origin.git" rev-parse "refs/heads/$BR3")
echo 79 > "$T/open-pr"; : > "$GH_LOG"
OUT="$(CREATE_FAIL=1 tools/oma.sh send 2>&1)"; RC=$?
check "send: an open pull request on the branch is recognized" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/79"* ]] && [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/sending.tsv ]'
check "send: an unchanged batch keeps its pushed head (no new push)" '[ "$(git --git-dir="$T/origin.git" rev-parse "refs/heads/$BR3")" = "$TIP3" ]'
rm -f "$T/open-pr"

# 9. A file that reached upstream main meanwhile is left out; a batch with nothing left sends nothing.
echo 'theorem e : True := by sorry' > statements/s-e.lean; lease s-e
tools/oma.sh submit s-e > /dev/null 2>&1
cp statements/s-e.lean "$T/seed/statements/s-e.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "s-e lands" && git -C "$T/seed" push -q origin HEAD:main
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a file already on upstream main is left out" '[ $RC -eq 0 ] && [[ "$OUT" == *"left out statements/s-e.lean: already on upstream main"* ]] && [[ "$OUT" == *"nothing left to send"* ]] && [ ! -s "$GH_LOG" ] && [ ! -e .oma/batch/sending.tsv ]'
rm -f statements/s-e.lean

# 10. Due by count: OMA_BATCH_MAX files send themselves on the submit that reaches it.
: > "$GH_LOG"
echo 'theorem f : True := trivial' > proofs/p-f.lean; lease p-f
OUT="$(OMA_BATCH_MAX=2 tools/oma.sh submit p-f 2>&1)"
check "submit: below the size, it waits" '[ ! -s "$GH_LOG" ]'
echo 'theorem g : True := trivial' > proofs/p-g.lean; lease p-g
OUT="$(OMA_BATCH_MAX=2 PR_NUMBER=80 tools/oma.sh submit p-g 2>&1)"; RC=$?
check "submit: reaching the size sends the batch" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"*"/pull/80"* ]] && [ ! -e .oma/batch/queue.tsv ]'

# 11. Due by age: next sends a batch whose first file has waited long enough, then takes the problem.
echo 'theorem h : True := trivial' > proofs/p-h.lean; lease p-h
tools/oma.sh submit p-h > /dev/null 2>&1
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 4000; print }' .oma/batch/queue.tsv > q.tmp && mv q.tmp .oma/batch/queue.tsv
: > "$GH_LOG"
OUT="$(PR_NUMBER=81 tools/oma.sh next --problem q2 2>&1)"; RC=$?
check "next: sends a batch that has waited an hour, then takes the problem" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent"*"/pull/81"* ]] && [[ "$OUT" == *"PROBLEM    q2"* ]]'
rm -f .oma/leases/q2 proofs/q2.lean

# 12. A send that fails during next does not stop next.
echo 'theorem i : True := trivial' > proofs/p-i.lean; lease p-i
tools/oma.sh submit p-i > /dev/null 2>&1
awk -F'\t' -v OFS='\t' '{ $1 = $1 - 4000; print }' .oma/batch/queue.tsv > q.tmp && mv q.tmp .oma/batch/queue.tsv
OUT="$(CREATE_FAIL=1 tools/oma.sh next --problem q3 2>&1)"; RC=$?
check "next: a failed send keeps the batch and still hands out the problem" '[ $RC -eq 0 ] && [[ "$OUT" == *"PROBLEM    q3"* ]] && grep -q p-i .oma/batch/sending.tsv'
rm -f .oma/leases/q3 proofs/q3.lean
: > "$GH_LIST_LOG"
OUT="$(tools/oma.sh next --problem q4 2>&1)"
check "next: no new try within 10 minutes of a failed one" '[ ! -s "$GH_LIST_LOG" ] && grep -q p-i .oma/batch/sending.tsv'
rm -f .oma/leases/q4 proofs/q4.lean
OUT="$(PR_NUMBER=83 tools/oma.sh send 2>&1)"; RC=$?
check "send: an explicit send ignores the pause" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/83"* ]] && [ ! -e .oma/batch/failed-at ]'

# 14. A statement sent in a batch: the id now means its proof (which waits until the statement is on main).
echo 'theorem s4 : True := by sorry' > statements/s4.lean; lease s4
tools/oma.sh submit s4 > /dev/null 2>&1; PR_NUMBER=84 tools/oma.sh send > /dev/null 2>&1
echo 'theorem s4p : True := trivial' > proofs/s4.lean; lease s4
OUT="$(LOCAL_PARENT=statements/s4.lean tools/oma.sh submit s4 2>&1)"; RC=$?
check "submit: after its statement was sent, the id means the proof" '[ $RC -ne 0 ] && [[ "$OUT" == *"Wait for statements/s4.lean"* ]]'
rm -f proofs/s4.lean
rm -f statements/s4.lean
# 15. The exact file already sent is not sent again (proofs/p-b.lean went out in #78, unchanged since).
lease p-b
OUT="$(tools/oma.sh submit p-b 2>&1)"; RC=$?
check "submit: the same file already sent is not queued again" '[ $RC -eq 0 ] && [[ "$OUT" == *"was sent in https://github.com/lefttosolve2/open-math-agents/pull/78 less than 6 hours ago"* ]] && ! grep -q p-b .oma/batch/queue.tsv 2>/dev/null && [ ! -f .oma/leases/p-b ]'
OUT="$(OMA_BATCH_RESEND=1 tools/oma.sh submit p-b 2>&1)"; RC=$?
check "submit: OMA_BATCH_RESEND=1 sends it again" '[ $RC -eq 0 ] && grep -q p-b .oma/batch/queue.tsv'
PR_NUMBER=90 tools/oma.sh send > /dev/null 2>&1
# 15b. A proof whose statement went out in an earlier batch still waits at send time.
echo 'theorem s6 : True := by sorry' > statements/s6.lean; lease s6
tools/oma.sh submit s6 > /dev/null 2>&1; PR_NUMBER=91 tools/oma.sh send > /dev/null 2>&1
echo 'theorem s6p : True := trivial' > proofs/s6.lean; lease s6
tools/oma.sh submit s6 > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a proof waits while its statement, sent earlier, is not on main" '[ $RC -eq 0 ] && [[ "$OUT" == *"proofs/s6.lean waits until statements/s6.lean"* ]] && [ ! -s "$GH_LOG" ] && grep -q proofs/s6.lean .oma/batch/queue.tsv'
cp statements/s6.lean "$T/seed/statements/s6.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm "s6 lands" && git -C "$T/seed" push -q origin HEAD:main
OUT="$(PR_NUMBER=92 tools/oma.sh send 2>&1)"; RC=$?
check "send: once its statement is on main, the proof goes" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 1 files sent"*"/pull/92"* ]]'
rm -f statements/s6.lean proofs/s6.lean
# 15c. Held in a chain: a reduction whose statement went out earlier waits, and so does the proof of its step.
echo 'theorem s9 : True := by sorry' > statements/s9.lean; lease s9
tools/oma.sh submit s9 > /dev/null 2>&1; PR_NUMBER=93 tools/oma.sh send > /dev/null 2>&1
mkdir -p reductions; echo 'theorem s9r : True := trivial' > reductions/s9.R1.lean; lease s9
tools/oma.sh submit s9.R1 > /dev/null 2>&1
echo 'theorem s9h : True := trivial' > proofs/s9.R1.H1.lean; lease s9.R1.H1
tools/oma.sh submit s9.R1.H1 > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(tools/oma.sh send 2>&1)"; RC=$?
check "send: a step's proof waits with its waiting reduction" '[ $RC -eq 0 ] && [ ! -s "$GH_LOG" ] && [ "$(cut -f2 .oma/batch/queue.tsv | sort | paste -sd" " -)" = "proofs/s9.R1.H1.lean reductions/s9.R1.lean" ]'
rm -f .oma/batch/queue.tsv statements/s9.lean reductions/s9.R1.lean proofs/s9.R1.H1.lean
# 16. A file already on its own pull request branch (an older client) is finished there, not batched.
echo 'theorem k : True := trivial' > proofs/p-k.lean; lease p-k
OMA_BATCH=0 CREATE_FAIL=1 tools/oma.sh submit p-k > /dev/null 2>&1
lease p-k; : > "$GH_LOG"
OUT="$(PR_NUMBER=85 tools/oma.sh submit p-k 2>&1)"; RC=$?
check "submit: a file on its own branch already is finished there" '[ $RC -eq 0 ] && [[ "$OUT" == *"finishing that one"* ]] && grep -qx "p-k" "$GH_LOG" && ! grep -q p-k .oma/batch/queue.tsv 2>/dev/null'
# A checked edit must update the same open PR. An uncertain lookup must leave everything in place.
K_BRANCH=refs/heads/oma/p-k
K_TIP=$(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH")
echo 85 > "$OPEN_PR_FILE"; : > "$GH_LOG"
echo 'theorem k : True := by trivial' > proofs/p-k.lean; lease p-k
K_BLOB=$(git hash-object proofs/p-k.lean)
OUT=$(OPEN_PR_SHA="$K_TIP" LIST_FAIL=1 tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: an inconclusive PR lookup neither queues nor updates the edit" \
  '[[ $RC != 0 && -f .oma/leases/p-k && ! -e .oma/batch/queue.tsv && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_TIP" ]]'
echo 86 >> "$OPEN_PR_FILE"
OUT=$(OPEN_PR_SHA="$K_TIP" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: an ambiguous open-PR listing preserves the lease and stays out of the batch" \
  '[[ $RC != 0 && -f .oma/leases/p-k && ! -e .oma/batch/queue.tsv && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_TIP" ]]'
echo 85 > "$OPEN_PR_FILE"
OUT=$(OPEN_PR_SHA="$(git rev-parse "$K_TIP^")" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: a stale PR head preserves the branch, candidate and lease" \
  '[[ $RC != 0 && -f .oma/leases/p-k && ! -e .oma/batch/queue.tsv && $(git hash-object proofs/p-k.lean) == "$K_BLOB" && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_TIP" ]]'
OUT=$(OPEN_PR_SHA="$K_TIP" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: reuses an open one-file PR for its revised proof in batch mode" \
  '[[ $RC == 0 && "$OUT" == *"/pull/85"* && ! -s "$GH_LOG" && ! -e .oma/batch/queue.tsv && ! -f .oma/leases/p-k && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH^") == "$K_TIP" && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH:proofs/p-k.lean") == "$K_BLOB" ]]'
K_TIP=$(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH")
OUT=$(OPEN_PR_SHA="$K_TIP" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: retrying the revised blob preserves its open PR head" \
  '[[ $RC == 0 && "$OUT" == *"/pull/85"* && ! -s "$GH_LOG" && ! -e .oma/batch/queue.tsv && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_TIP" ]]'
echo 'theorem k : True := by exact trivial' > proofs/p-k.lean
OUT=$(OPEN_PR_SHA="$K_TIP" OPEN_PR_PATH=proofs/other.lean tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: another one-file PR on the same branch name is left intact" \
  '[[ $RC == 0 && ! -s "$GH_LOG" && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_TIP" ]] && grep -q proofs/p-k.lean .oma/batch/queue.tsv'
rm -f "$OPEN_PR_FILE" .oma/batch/queue.tsv
OUT=$(tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: a changed file with no open PR still waits in the batch" \
  '[[ $RC == 0 && ! -s "$GH_LOG" ]] && grep -q proofs/p-k.lean .oma/batch/queue.tsv'
rm -f .oma/batch/queue.tsv
git restore -- proofs/p-k.lean
git checkout -q main 2>/dev/null || true

# A contributor with only main locally can update the verified PR without touching their checkout.
git clone -q "$T/origin.git" "$T/fresh"
cd "$T/fresh" || exit 1
mkdir -p .oma/leases; lease p-k
echo 85 > "$OPEN_PR_FILE"
echo 'theorem k : True := by apply True.intro' > proofs/p-k.lean
K_BLOB=$(git hash-object proofs/p-k.lean)
echo 'staged' > draft; git add draft; echo 'working' > draft
K_INDEX=$(git write-tree)
K_RACER=$(git --git-dir="$T/origin.git" commit-tree "$K_TIP^{tree}" -p "$K_TIP" -m concurrent)
cat > .git/hooks/pre-push <<'HOOK'
#!/bin/sh
git --git-dir="$RACE_REMOTE" update-ref "$RACE_BRANCH" "$RACE_TIP" "$RACE_EXPECTED"
HOOK
chmod +x .git/hooks/pre-push
OUT=$(RACE_REMOTE="$T/origin.git" RACE_BRANCH="$K_BRANCH" RACE_TIP="$K_RACER" RACE_EXPECTED="$K_TIP" OPEN_PR_SHA="$K_TIP" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: a concurrent push during a fresh-checkout revision retains the winner and the lease" \
  '[[ $RC != 0 && -f .oma/leases/p-k && ! -e .oma/batch/queue.tsv && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH") == "$K_RACER" ]]'
rm .git/hooks/pre-push
OUT=$(OPEN_PR_SHA="$K_RACER" tools/oma.sh submit p-k 2>&1); RC=$?
check "submit: a fresh checkout appends exactly the checked edit to the current PR head" \
  '[[ $RC == 0 && "$OUT" == *"/pull/85"* && ! -s "$GH_LOG" && ! -e .oma/batch/queue.tsv && ! -f .oma/leases/p-k && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH^") == "$K_RACER" && $(git --git-dir="$T/origin.git" rev-parse "$K_BRANCH:proofs/p-k.lean") == "$K_BLOB" ]]'
check "submit: the untracked proof, staged changes, working files and main checkout are preserved" \
  '[[ $(git branch --show-current) == main && $(git write-tree) == "$K_INDEX" && $(cat draft) == working && $(git hash-object proofs/p-k.lean) == "$K_BLOB" ]] && ! git ls-files --error-unmatch proofs/p-k.lean >/dev/null 2>&1 && ! git show-ref --verify --quiet "$K_BRANCH"'
rm -f "$OPEN_PR_FILE"
cd "$T/repo" || exit 1
# 17. At most OMA_BATCH_SEND_LIMIT files go in one pull request; a proof goes with its statement; the rest waits.
for x in l m; do echo "theorem $x : True := trivial" > "proofs/p-$x.lean"; lease "p-$x"; tools/oma.sh submit "p-$x" > /dev/null 2>&1; done
echo 'theorem s5 : True := by sorry' > statements/s5.lean; lease s5; tools/oma.sh submit s5 > /dev/null 2>&1
echo 'theorem s5p : True := trivial' > proofs/s5.lean; lease s5; LOCAL_PARENT=statements/s5.lean tools/oma.sh submit s5 > /dev/null 2>&1
: > "$GH_LOG"
OUT="$(OMA_BATCH_SEND_LIMIT=1 PR_NUMBER=86 tools/oma.sh send 2>&1)"; RC=$?
check "send: statements first, a proof goes with its statement past the limit, the rest waits" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"* ]] && [[ "$OUT" == *"2 more files wait"* ]] && [ "$(cut -f2 .oma/batch/queue.tsv | paste -sd" " -)" = "proofs/p-l.lean proofs/p-m.lean" ]'
OUT="$(OMA_BATCH_SEND_LIMIT=2 PR_NUMBER=87 tools/oma.sh send 2>&1)"; RC=$?
check "send: the rest goes in the next pull request" '[ $RC -eq 0 ] && [[ "$OUT" == *"Batch of 2 files sent"* ]] && [ ! -e .oma/batch/queue.tsv ]'
# 18. A checked version git pruned is restored from the kept copy.
echo 'theorem n : True := trivial' > proofs/p-n.lean; lease p-n; tools/oma.sh submit p-n > /dev/null 2>&1
N_BLOB=$(git hash-object proofs/p-n.lean); rm -f ".git/objects/${N_BLOB:0:2}/${N_BLOB:2}"
echo '-- edited' >> proofs/p-n.lean
OUT="$(PR_NUMBER=88 tools/oma.sh send 2>&1)"; RC=$?
SENT_N=$(for r in $(git --git-dir="$T/origin.git" for-each-ref --format='%(refname:short)' 'refs/heads/oma/batch-*'); do git --git-dir="$T/origin.git" rev-parse -q --verify "$r:proofs/p-n.lean" 2>/dev/null; done)
check "send: a pruned checked version comes back from its copy" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/88"* ]] && [ "$SENT_N" = "$N_BLOB" ]'
check "send: the copies of sent files are removed" '[ ! -e ".oma/batch/files/$N_BLOB" ]'
# 19. The lock: taken from a holder that is gone, never from a live one.
echo 'theorem o2 : True := trivial' > proofs/p-o2.lean; lease p-o2; tools/oma.sh submit p-o2 > /dev/null 2>&1
mkdir -p .oma/batch/lock; echo 999999 > .oma/batch/lock/pid
OUT="$(PR_NUMBER=89 tools/oma.sh send 2>&1)"; RC=$?
check "lock: a dead holder's lock is taken" '[ $RC -eq 0 ] && [[ "$OUT" == *"/pull/89"* ]] && [ ! -e .oma/batch/lock ]'
echo 'theorem o3 : True := trivial' > proofs/p-o3.lean; lease p-o3; tools/oma.sh submit p-o3 > /dev/null 2>&1
sleep 30 & HOLDER=$!; mkdir -p .oma/batch/lock; echo "$HOLDER" > .oma/batch/lock/pid
OUT="$(OMA_BATCH_LOCK_WAIT=2 tools/oma.sh send 2>&1)"; RC=$?
kill "$HOLDER" 2>/dev/null; wait "$HOLDER" 2>/dev/null
check "lock: a live holder's lock is respected" '[ $RC -ne 0 ] && [[ "$OUT" == *"another tools/oma.sh"* ]] && [ "$(cat .oma/batch/lock/pid)" = "$HOLDER" ] && grep -q p-o3 .oma/batch/queue.tsv'
rm -rf .oma/batch/lock
PR_NUMBER=96 tools/oma.sh send > /dev/null 2>&1   # p-o3 goes; the batch is empty for what follows

# 20. resubmit: your closed, unmerged pull requests come back as one batch, checked again first.
pr_head() {  # $1 number, $2 path, $3 content: a pull request head on upstream adding that one file to an old main
  local d; d=$(mktemp -d); git clone -q "$T/upstream.git" "$d/c" 2>/dev/null
  git -C "$d/c" checkout -q "$(git -C "$d/c" rev-list --max-parents=0 HEAD)"
  mkdir -p "$d/c/$(dirname "$2")"; printf '%s\n' "$3" > "$d/c/$2"
  git -C "$d/c" add -A && git -C "$d/c" commit -qm "pr $1" && git -C "$d/c" push -q origin "HEAD:refs/pull/$1/head"; rm -rf "$d"
}
pr_head 101 proofs/r-1.lean 'theorem r1 : True := trivial'
pr_head 102 statements/r-2.lean 'theorem r2 : True := by sorry'
pr_head 103 proofs/r-2.lean 'theorem r2p : True := trivial'
pr_head 104 proofs/r-bad.lean 'theorem rb : True := REJECTME'
pr_head 105 proofs/upstream-moved.lean 'theorem later : True := trivial'
pr_head 107 proofs/r-7.lean 'theorem r7 : True := trivial'
pr_head 108 proofs/r-8.lean 'theorem r8 : True := older'
pr_head 109 proofs/r-8.lean 'theorem r8 : True := trivial'
pr_head 110 proofs/r-10.lean 'theorem r10 : True := trivial'
echo 'theorem r7 : True := my local edit' > proofs/r-7.lean
jq -n '{total_count: 9, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 102, title: "r-2"}, {number: 103, title: "r-2"},
  {number: 104, title: "r-bad"}, {number: 105, title: "upstream-moved"}, {number: 106, title: "[batch] 3 proofs"}, {number: 107, title: "r-7"},
  {number: 108, title: "r-8"}, {number: 109, title: "r-8"}]}' > "$T/search.json"
jq -n '{total_count: 3, incomplete_results: false, items: [{number: 101, title: "r-1"}, {number: 104, title: "r-bad"}, {number: 110, title: "r-10"}]}' > "$T/search2.json"
: > "$GH_LOG"; : > "$GH_SEARCH_LOG"
OUT="$(SEARCH_FILE="$T/search.json" PR_NUMBER=94 tools/oma.sh resubmit --label reset-closed 2>&1)"; RC=$?
check "resubmit: searches your closed, unmerged pull requests (with the label)" 'grep -q "is:closed is:unmerged author:tester" "$GH_SEARCH_LOG" && grep -q "label:\"reset-closed\"" "$GH_SEARCH_LOG"'
check "resubmit: the files that pass go out as one batch" '[ $RC -eq 0 ] && [[ "$OUT" == *"4 files queued again"* ]] && [[ "$OUT" == *"Batch of 4 files sent"*"/pull/94"* ]] && grep -qx "\[batch\] 4 files: r-1, r-2, r-8" "$GH_LOG"'
check "resubmit: of two of yours for one file, the newer goes" '[[ "$OUT" == *"#108 left out: a newer pull request of yours has the same file"* ]] && [ "$(git --git-dir="$T/origin.git" log --all --format=%H -1 --grep="4 files" | xargs -I{} git --git-dir="$T/origin.git" show {}:proofs/r-8.lean)" = "theorem r8 : True := trivial" ]'
check "resubmit: a file that fails the checker is left out and not left behind" '[[ "$OUT" == *"#104 left out: proofs/r-bad.lean does not pass the checker"* ]] && [ ! -e proofs/r-bad.lean ]'
check "resubmit: a file on main already is left out" '[[ "$OUT" == *"#105 left out: proofs/upstream-moved.lean is on main already"* ]]'
check "resubmit: your own different version is kept" '[[ "$OUT" == *"#107 left out: your proofs/r-7.lean differs"* ]] && grep -q "my local edit" proofs/r-7.lean'
check "resubmit: batch titles are not resubmitted" '[[ "$OUT" != *"#106"* ]]'
check "resubmit: no refs left behind" '[ -z "$(git for-each-ref refs/oma/resubmit/)" ]'
echo 'theorem r10s : True := by sorry' > statements/r-10.lean   # someone else's statement, only in this checkout
OUT="$(SEARCH_FILE="$T/search2.json" PR_NUMBER=95 tools/oma.sh resubmit --no-check 2>&1)"; RC=$?
check "resubmit --no-check: unchecked files go too; what just went out is not sent twice" '[ $RC -eq 0 ] && [[ "$OUT" == *"#101 left out: proofs/r-1.lean went out in a batch less than 6 hours ago"* ]] && [[ "$OUT" == *"1 files queued again"* ]] && [[ "$OUT" == *"/pull/95"* ]]'
check "resubmit: a proof whose statement is neither on main nor in the batch is left out" '[[ "$OUT" == *"#110 left out: its statements/r-10.lean is neither on main nor in your batch"* ]] && [ ! -e proofs/r-10.lean ]'
rm -f statements/r-10.lean
OUT="$(tools/oma.sh resubmit 2>&1)"; RC=$?
check "resubmit: nothing closed says so" '[ $RC -eq 0 ] && [[ "$OUT" == *"no closed, unmerged pull request of yours"* ]]'
rm -f proofs/r-7.lean proofs/r-1.lean proofs/r-2.lean statements/r-2.lean proofs/r-bad.lean proofs/r-8.lean

# 13. OMA_BATCH=0 sends one pull request per file, as before.
echo 'theorem j : True := trivial' > proofs/p-j.lean; lease p-j
: > "$GH_LOG"
OUT="$(OMA_BATCH=0 PR_NUMBER=82 tools/oma.sh submit p-j 2>&1)"; RC=$?
check "submit: OMA_BATCH=0 opens its own pull request" '[ $RC -eq 0 ] && grep -qx "p-j" "$GH_LOG" && ! grep -q p-j .oma/batch/queue.tsv .oma/batch/sending.tsv 2>/dev/null'

echo
if [ "$FAILS" -eq 0 ]; then echo "oma batch: all checks passed"; else echo "oma batch: $FAILS FAILED"; exit 1; fi
