-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema

open SimpleGraph OmegaMath.MixedAdjacency
open D5.S3.Combinatorics.Graph.ZeroForcing.GridPowerZeroForcingRefutation (graphPower)

private theorem largestPowerEigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) (α : ℝ) :
    DasAshniSangeetha.largestPowerEigenvalue G k α = mixedTop (graphPower G k) α := by
  change sSup (spectrum ℝ (mixedMatrix (graphPower G k) α)) = mixedTop (graphPower G k) α
  exact (mixedTop_isGreatest (graphPower G k) α).csSup_eq

private theorem extremaAtOrder {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {n k : ℕ} (hCard : Fintype.card V = n)
    (hk : 1 ≤ k) {α : ℝ} (hα : 0 ≤ α) (hαlt : α < 1) :
    mixedTop (graphPower (pathGraph n) k) α ≤ mixedTop (graphPower G k) α ∧
      mixedTop (graphPower G k) α ≤ (n : ℝ) - 1 ∧
      (mixedTop (graphPower G k) α = mixedTop (graphPower (pathGraph n) k) α ↔
        n ≤ k + 1 ∨ Nonempty (pathGraph n ≃g G)) ∧
      (mixedTop (graphPower G k) α = (n : ℝ) - 1 ↔ ∀ u v, G.dist u v ≤ k) := by
  subst n
  exact D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema.result G hG hk hα hαlt

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hn hk α hα hαlt G hG
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hCard : Fintype.card (Fin n) = n := Fintype.card_fin n
  simp only [largestPowerEigenvalue_eq]
  refine ⟨extremaAtOrder G hG hCard hk hα hαlt, ?_⟩
  have hComplete := extremaAtOrder (⊤ : SimpleGraph (Fin n))
    SimpleGraph.connected_top hCard hk hα hαlt
  apply hComplete.2.2.2.mpr
  intro u v
  by_cases huv : u = v
  · subst v
    simpa only [SimpleGraph.dist_self] using Nat.zero_le k
  · have hAdj : (⊤ : SimpleGraph (Fin n)).Adj u v := (SimpleGraph.top_adj u v).mpr huv
    have hDist : (⊤ : SimpleGraph (Fin n)).dist u v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hAdj
    simpa only [hDist] using hk
