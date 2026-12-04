import OMAStatements.S_mo_402538

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X inst pool selected hs x y hy hx
  calc
    Metric.infDist y (insert x selected) ≤ Metric.infDist y selected :=
      Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs
    _ ≤ Metric.infDist x selected := hx y hy
