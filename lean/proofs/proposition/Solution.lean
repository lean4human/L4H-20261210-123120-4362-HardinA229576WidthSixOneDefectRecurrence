-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229576

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def hardin229576EdgeEquiv (n k : ℕ) :
    Hardin229576.Edge n k ≃ KingGrid.Edge n k where
  toFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  invFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem hardin229576_oneDefect {n k : ℕ}
    (f : Hardin229576.Cell n k → Fin 4) :
    Hardin229576.OneDefect f ↔ KingGrid.OneDefect f := by
  rw [KingGrid.oneDefect_iff]
  unfold Hardin229576.OneDefect
  let e := hardin229576EdgeEquiv n k
  have hmono (d : Hardin229576.Edge n k) :
      Hardin229576.mono f d ↔ KingGrid.mono f (e d) := by
    cases d <;> rfl
  constructor
  · rintro ⟨d, hd, hu⟩
    refine ⟨e d, (hmono d).mp hd, ?_⟩
    intro a ha
    have ha' : Hardin229576.mono f (e.symm a) :=
      (hmono (e.symm a)).mpr (by simpa only [Equiv.apply_symm_apply] using ha)
    calc
      a = e (e.symm a) := (e.apply_symm_apply a).symm
      _ = e d := congrArg (fun x => e x) (hu (e.symm a) ha')
  · rintro ⟨d, hd, hu⟩
    refine ⟨e.symm d, (hmono (e.symm d)).mpr ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hd
    · intro a ha
      apply e.injective
      rw [e.apply_symm_apply]
      exact hu (e a) ((hmono a).mp ha)

private theorem hardin229576_count_eq (n k : ℕ) :
    Hardin229576.T n k = KingGrid.T n k := by
  classical
  unfold Hardin229576.T KingGrid.T
  apply congrArg (fun s : Finset (Hardin229576.Cell n k → Fin 4) => s.card)
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (Hardin229576.OneDefect f ∧ Hardin229576.normal f) ↔
    (KingGrid.OneDefect f ∧ Hardin229576.normal f)
  rw [hardin229576_oneDefect]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  simp only [hardin229576_count_eq]
  exact HardinA229576.result n hn
