import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Metric

/- The graph, eigenvalue count and list of signatures follow TrureTuring (Apache-2.0),
   SchmidtTuraProblem82.lean and SchmidtTuraProblem84.lean at
   6a8f937d37846efcc7c664305f7b5038f5239c57. -/

/-- The four-level threshold graph from the alternating zero and one runs. -/
def SchmidtTuraFourLevels.signatureGraph (x : Fin 8 → ℕ) :
    SimpleGraph (Σ i : Fin 8, Fin (x i)) where
  Adj u v := u ≠ v ∧ (max u.1 v.1).val % 2 = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The real matrix of shortest-path distances. -/
noncomputable def SchmidtTuraFourLevels.distanceMatrix (x : Fin 8 → ℕ) :
    Matrix (Σ i : Fin 8, Fin (x i)) (Σ i : Fin 8, Fin (x i)) ℝ :=
  fun u v => (signatureGraph x).dist u v

theorem SchmidtTuraFourLevels.distanceMatrix_hermitian (x : Fin 8 → ℕ) :
    (distanceMatrix x).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, distanceMatrix]
  exact congrArg (fun n : ℕ => (n : ℝ)) SimpleGraph.dist_comm

/-- Strictly positive eigenvalues of the distance matrix, counted with multiplicity. -/
noncomputable def SchmidtTuraFourLevels.positiveCount (x : Fin 8 → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => 0 < (distanceMatrix_hermitian x).eigenvalues i)).card

/-- Positive signatures whose distance matrix has at least two positive eigenvalues. -/
def SchmidtTuraFourLevels.Qualifies (x : Fin 8 → ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ 2 ≤ positiveCount x

/-- The candidate rows in creation order `t₁, s₁, t₂, s₂, t₃, s₃, t₄, s₄`. -/
def SchmidtTuraFourLevels.rows : List (List ℕ) :=
  [
    [1, 1, 1, 1, 1, 1, 1, 3],
    [1, 1, 1, 1, 1, 2, 1, 2],
    [1, 1, 1, 1, 1, 2, 2, 1],
    [1, 1, 1, 1, 1, 3, 1, 1],
    [1, 1, 1, 1, 2, 1, 1, 2],
    [1, 1, 1, 1, 2, 1, 11, 1],
    [1, 1, 1, 1, 2, 2, 1, 1],
    [1, 1, 1, 1, 3, 1, 3, 1],
    [1, 1, 1, 1, 4, 1, 2, 1],
    [1, 1, 1, 1, 6, 1, 1, 1],
    [1, 1, 1, 2, 2, 1, 9, 1],
    [1, 1, 1, 3, 1, 2, 1, 1],
    [1, 1, 1, 3, 2, 1, 7, 1],
    [1, 1, 1, 4, 2, 1, 5, 1],
    [1, 1, 1, 5, 1, 1, 1, 2],
    [1, 1, 1, 5, 1, 1, 5, 1],
    [1, 1, 1, 5, 2, 1, 3, 1],
    [1, 1, 1, 5, 3, 1, 2, 1],
    [1, 1, 1, 5, 5, 1, 1, 1],
    [1, 1, 1, 6, 1, 1, 1, 1],
    [1, 1, 2, 1, 1, 1, 1, 2],
    [1, 1, 2, 1, 1, 1, 2, 1],
    [1, 1, 2, 1, 1, 2, 1, 1],
    [1, 1, 2, 1, 3, 1, 1, 1],
    [1, 1, 2, 2, 1, 1, 1, 1],
    [1, 1, 3, 1, 1, 1, 1, 1],
    [1, 2, 1, 1, 1, 2, 1, 1],
    [1, 2, 1, 1, 2, 1, 7, 1],
    [1, 2, 1, 2, 2, 1, 5, 1],
    [1, 2, 1, 3, 1, 1, 1, 2],
    [1, 2, 1, 3, 1, 1, 5, 1],
    [1, 2, 1, 3, 2, 1, 3, 1],
    [1, 2, 1, 3, 3, 1, 2, 1],
    [1, 2, 1, 3, 5, 1, 1, 1],
    [1, 2, 1, 4, 1, 1, 1, 1],
    [1, 2, 2, 1, 1, 1, 1, 1],
    [1, 3, 1, 1, 2, 1, 5, 1],
    [1, 3, 1, 2, 1, 1, 1, 2],
    [1, 3, 1, 2, 1, 1, 9, 1],
    [1, 3, 1, 2, 2, 1, 3, 1],
    [1, 3, 1, 2, 3, 1, 2, 1],
    [1, 3, 1, 2, 5, 1, 1, 1],
    [1, 3, 1, 3, 1, 1, 1, 1],
    [1, 4, 1, 2, 1, 1, 5, 1],
    [1, 5, 1, 1, 1, 1, 1, 2],
    [1, 5, 1, 1, 1, 1, 37, 1],
    [1, 5, 1, 1, 2, 1, 4, 1],
    [1, 5, 1, 1, 3, 1, 2, 1],
    [1, 5, 1, 1, 5, 1, 1, 1],
    [1, 5, 1, 2, 1, 1, 3, 1],
    [1, 5, 1, 2, 2, 1, 2, 1],
    [1, 5, 1, 2, 4, 1, 1, 1],
    [1, 6, 1, 1, 1, 1, 21, 1],
    [1, 7, 1, 1, 1, 1, 15, 1],
    [1, 7, 1, 2, 1, 1, 2, 1],
    [1, 7, 1, 2, 3, 1, 1, 1],
    [1, 8, 1, 1, 1, 1, 13, 1],
    [1, 9, 1, 1, 1, 1, 11, 1],
    [1, 9, 1, 1, 2, 1, 3, 1],
    [1, 9, 1, 2, 2, 1, 1, 1],
    [1, 10, 1, 1, 1, 1, 10, 1],
    [1, 11, 1, 1, 1, 1, 9, 1],
    [1, 11, 1, 2, 1, 1, 1, 1],
    [1, 13, 1, 1, 1, 1, 8, 1],
    [1, 15, 1, 1, 1, 1, 7, 1],
    [1, 21, 1, 1, 1, 1, 6, 1],
    [1, 37, 1, 1, 1, 1, 5, 1],
    [2, 1, 1, 1, 1, 1, 1, 2],
    [2, 1, 1, 1, 1, 1, 5, 1],
    [2, 1, 1, 1, 1, 2, 1, 1],
    [2, 1, 1, 1, 2, 1, 3, 1],
    [2, 1, 1, 1, 3, 1, 2, 1],
    [2, 1, 1, 1, 5, 1, 1, 1],
    [2, 1, 1, 2, 1, 1, 1, 1],
    [2, 1, 2, 1, 1, 1, 1, 1],
    [3, 1, 1, 1, 1, 1, 1, 1]
  ]

/-- Interpret each eight-element row as a signature indexed by its creation runs. -/
def SchmidtTuraFourLevels.minima : List (Fin 8 → ℕ) :=
  rows.map (fun row i => row[i.val]?.getD 0)

/-- Schmidt–Tura, Problem 8.2, four levels. -/
def wishpool_target_prop : Prop :=
  SchmidtTuraFourLevels.minima.length = 76 ∧
  (∀ x : Fin 8 → ℕ,
    Minimal SchmidtTuraFourLevels.Qualifies x ↔ x ∈ SchmidtTuraFourLevels.minima) ∧
  (∀ x : Fin 8 → ℕ, (∀ i, 0 < x i) →
    (2 ≤ SchmidtTuraFourLevels.positiveCount x ↔
      ∃ row ∈ SchmidtTuraFourLevels.minima, row ≤ x))
