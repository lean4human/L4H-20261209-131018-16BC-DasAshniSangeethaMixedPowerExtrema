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

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hn hk α hα hαlt G hG
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hExtrema := D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema.result G hG hk hα hαlt
  have hComplete := D5.S3.Combinatorics.SpectralGraph.MixedPowerExtrema.result
    (⊤ : SimpleGraph (Fin n)) SimpleGraph.connected_top hk hα hαlt
  simp only [Fintype.card_fin] at hExtrema hComplete
  have hAttained := hComplete.2.2.2.mpr (by
    intro u v
    by_cases h : u = v
    · subst v
      simpa only [SimpleGraph.dist_self] using (Nat.zero_le k)
    · have hDistance : (⊤ : SimpleGraph (Fin n)).dist u v = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr h
      simpa only [hDistance] using hk)
  simpa only [largestPowerEigenvalue_eq] using And.intro hExtrema hAttained
