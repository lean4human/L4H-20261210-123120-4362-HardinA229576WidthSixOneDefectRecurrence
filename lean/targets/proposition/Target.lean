import Mathlib

abbrev Hardin229576.Cell (n k : ℕ) := Fin n × Fin k

inductive Hardin229576.Edge (n k : ℕ)
  | H (i : Fin n) (j : Fin (k - 1))
  | V (i : Fin (n - 1)) (j : Fin k)
  | D (i : Fin (n - 1)) (j : Fin (k - 1))
  | A (i : Fin (n - 1)) (j : Fin (k - 1))

def Hardin229576.lo {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

def Hardin229576.hi {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

def Hardin229576.first {n k : ℕ} : Hardin229576.Edge n k → Hardin229576.Cell n k
  | .H i j => (i, Hardin229576.lo j)
  | .V i j => (Hardin229576.lo i, j)
  | .D i j => (Hardin229576.lo i, Hardin229576.lo j)
  | .A i j => (Hardin229576.lo i, Hardin229576.hi j)

def Hardin229576.second {n k : ℕ} : Hardin229576.Edge n k → Hardin229576.Cell n k
  | .H i j => (i, Hardin229576.hi j)
  | .V i j => (Hardin229576.hi i, j)
  | .D i j => (Hardin229576.hi i, Hardin229576.hi j)
  | .A i j => (Hardin229576.hi i, Hardin229576.lo j)

def Hardin229576.mono {n k : ℕ} (f : Hardin229576.Cell n k → Fin 4)
    (e : Hardin229576.Edge n k) : Prop :=
  f (Hardin229576.first e) = f (Hardin229576.second e)

def Hardin229576.OneDefect {n k : ℕ} (f : Hardin229576.Cell n k → Fin 4) : Prop :=
  ∃! e : Hardin229576.Edge n k, Hardin229576.mono f e

def Hardin229576.normal {n k : ℕ} (f : Hardin229576.Cell n k → Fin 4) : Prop :=
  ∀ (i : Fin (n * k)) (b : Fin 4), b < f (finProdFinEquiv.symm i) →
    ∃ j : Fin (n * k), j < i ∧ f (finProdFinEquiv.symm j) = b

noncomputable def Hardin229576.T (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Hardin229576.Cell n k → Fin 4 =>
    Hardin229576.OneDefect f ∧ Hardin229576.normal f)).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 7 < n →
    (Hardin229576.T n 6 : ℤ) =
      6 * (Hardin229576.T (n - 1) 6 : ℤ) - 13 * (Hardin229576.T (n - 2) 6 : ℤ) +
      12 * (Hardin229576.T (n - 3) 6 : ℤ) - 4 * (Hardin229576.T (n - 4) 6 : ℤ)
