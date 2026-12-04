import OMAStatements.S_mo_393746

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro J R _ _ _ M N h _ _ hcont hsurj hcompact y hy
  let Fiber (j : J) := {x : M.obj j // h.app j x = y j}
  have mapsToFiber {j k : J} (f : j ⟶ k) (x : Fiber j) :
      h.app k (M.map f x.val) = y k := calc
    h.app k (M.map f x.val) = N.map f (h.app j x.val) :=
      ConcreteCategory.congr_hom (h.naturality f) x.val
    _ = y k := (congrArg (fun z => N.map f z) x.property).trans (hy f)
  let fiberMap {j k : J} (f : j ⟶ k) : C(Fiber j, Fiber k) :=
    ⟨fun x => ⟨M.map f x.val, mapsToFiber f x⟩,
      ((hcont f).comp continuous_subtype_val).subtype_mk (mapsToFiber f)⟩
  let F : J ⥤ TopCat :=
    { obj := fun j => TopCat.of (Fiber j)
      map := fun f => TopCat.ofHom (fiberMap f)
      map_id := by
        intro j
        apply TopCat.ext
        intro x
        apply Subtype.ext
        change M.map (𝟙 j) x.val = x.val
        rw [M.map_id, ModuleCat.id_apply]
      map_comp := by
        intro j k l f g
        apply TopCat.ext
        intro x
        apply Subtype.ext
        change M.map (f ≫ g) x.val = M.map g (M.map f x.val)
        rw [M.map_comp, ModuleCat.comp_apply] }
  let nonemptyFiber (j : J) : Nonempty (F.obj j) := by
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  let compactFiber (j : J) : CompactSpace (F.obj j) :=
    isCompact_iff_compactSpace.mp (hcompact j (y j))
  let hausdorffFiber (j : J) : T2Space (F.obj j) := by
    change T2Space (Fiber j)
    infer_instance
  obtain ⟨⟨x, hx⟩⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  refine ⟨fun j => (x j).val, ?_, fun j => (x j).property⟩
  intro j k f
  exact congrArg Subtype.val (hx f)
