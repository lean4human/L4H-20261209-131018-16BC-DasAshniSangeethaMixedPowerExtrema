import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric

open SimpleGraph

/-- The distance power joins distinct vertices at distance at most `k`. -/
noncomputable def DasAshniSangeetha.graphPower {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ (k : ℕ∞)
  symm.symm u v h := ⟨h.1.symm, by simpa only [G.edist_comm] using h.2⟩
  loopless.irrefl u h := h.1 rfl

/-- The Nikiforov matrix of a finite simple graph. -/
noncomputable def DasAshniSangeetha.mixedMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  α • G.degMatrix ℝ + (1 - α) • G.adjMatrix ℝ

/-- The largest real eigenvalue of the matrix of the distance power on a nonempty vertex set. -/
noncomputable def DasAshniSangeetha.largestPowerEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (α : ℝ) : ℝ :=
  sSup (spectrum ℝ (DasAshniSangeetha.mixedMatrix (DasAshniSangeetha.graphPower G k) α))

/-- Question 5.1, including both extremal values and all equality cases. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 0 < n → 1 ≤ k → ∀ (α : ℝ), 0 ≤ α → α < 1 →
    ∀ (G : SimpleGraph (Fin n)), G.Connected →
      let topValue := fun H : SimpleGraph (Fin n) => DasAshniSangeetha.largestPowerEigenvalue H k α
      ((topValue (pathGraph n) ≤ topValue G) ∧
        (topValue G ≤ (n : ℝ) - 1) ∧
        (topValue G = topValue (pathGraph n) ↔ n ≤ k + 1 ∨ Nonempty (pathGraph n ≃g G)) ∧
        (topValue G = (n : ℝ) - 1 ↔ ∀ u v, G.dist u v ≤ k)) ∧
      topValue (⊤ : SimpleGraph (Fin n)) = (n : ℝ) - 1
