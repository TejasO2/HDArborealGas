import ArborealGas.Main
import ArborealGas.FiniteForestLaw

/-! # Uniqueness of the stationary Gibbs edge law -/

namespace ArborealGas

open MeasureTheory ProbabilityTheory

/-- Adjoin the resampled edges to the retained finite forest. -/
def assembleForest {d : ℕ} (sample : FiniteForestData d × Configuration d) :
    Configuration d :=
  let joined : SimpleGraph (Lattice d) := sample.1.2 ⊔ sample.2
  joined

theorem measurable_assembleForest {d : ℕ} : Measurable (@assembleForest d) := by
  apply measurable_generateFrom
  rintro _ ⟨a, b, rfl⟩
  have hFinite : Measurable (fun p : FiniteForestData d × Configuration d => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hSample : Measurable (fun p : FiniteForestData d × Configuration d => p.2) :=
    measurable_snd
  simpa only [Set.preimage_setOf_eq, assembleForest, SimpleGraph.sup_adj, Set.setOf_or] using
    (hFinite (measurableSet_edge a b)).union (hSample (measurableSet_edge a b))

/-- The resampling form of Halberstam–Hutchcroft, Theorem 1.3(2).

The kernel represents the wired uniform spanning forest of the lattice
induced by the infinite-site mask, as an ambient edge configuration.
The composition-product first samples the mask and finite forest, then uses
the mask to sample the infinite edges. Assembling the two forests gives the
original law. The same kernel applies to all stationary wired Gibbs laws. -/
structure WiredUSFResampling (d : ℕ) where
  kernel : Kernel (Lattice d → Bool) (Configuration d)
  probability : IsMarkovKernel kernel
  resampling_eq : ∀ {β : ℝ} {μ : Measure (Configuration d)}, IsWiredGibbs β μ →
    TranslationInvariantLaw μ →
      μ = ((μ.map finiteForestData).compProd (kernel.comap Prod.fst measurable_fst)).map
        assembleForest

/-- The common finite forest law and the wired spanning-forest resampling
rule determine the full Gibbs edge law. -/
theorem wiredGibbsEdgeLaw_eq_of_delta_eq {d : ℕ} {β : ℝ}
    (resampling : WiredUSFResampling d) {μ ν : Measure (Configuration d)}
    (hμ : IsWiredGibbs β μ) (hμstat : TranslationInvariantLaw μ)
    (hν : IsWiredGibbs β ν) (hνstat : TranslationInvariantLaw ν)
    (hδ : δ μ = δ ν) : μ = ν := by
  have hFin := finiteForestData_map_eq_of_delta_eq hμ hν hδ
  calc
    μ = ((μ.map finiteForestData).compProd
        (resampling.kernel.comap Prod.fst measurable_fst)).map assembleForest :=
      resampling.resampling_eq hμ hμstat
    _ = ((ν.map finiteForestData).compProd
        (resampling.kernel.comap Prod.fst measurable_fst)).map assembleForest := by rw [hFin]
    _ = ν := (resampling.resampling_eq hν hνstat).symm

/-- In the regime of `highDimensionalArborealGas`, there is at most one
translation-invariant wired Gibbs law on the occupied lattice edges.
The wired spanning-forest resampling input is Halberstam–Hutchcroft,
Theorem 1.3(2). -/
theorem highDimensionalArborealGas_atMostOneGibbsLaw {d : ℕ}
    {ι : Type*} [MeasurableSpace ι] (scale : TorusScale) (β₀ : ℝ)
    (periodic : ∀ β > β₀, PeriodicData d β scale)
    (decomposes : ∀ β > β₀, ∀ μ : Measure (Configuration d), IsWiredGibbs β μ →
      TranslationInvariantLaw μ → Nonempty (WiredErgodicDecomposition β μ ι))
    (spatial : SpatialErgodicInput (d := d))
    (oneEnded : OneEndedInput (d := d))
    (covering : StrongRayleighStochasticCovering)
    (resampling : WiredUSFResampling d) :
    ∀ β, β₀ < β → ∀ μ ν : Measure (Configuration d),
      IsWiredGibbs β μ → TranslationInvariantLaw μ →
        IsWiredGibbs β ν → TranslationInvariantLaw ν → μ = ν := by
  intro β hβ μ ν hμ hμstat hν hνstat
  let P := periodic β hβ
  obtain ⟨Dμ⟩ := decomposes β hβ μ hμ hμstat
  obtain ⟨Dν⟩ := decomposes β hβ ν hν hνstat
  obtain ⟨Mμ⟩ := Dμ.toMixture (P := P) spatial oneEnded covering
  obtain ⟨Mν⟩ := Dν.toMixture (P := P) spatial oneEnded covering
  have hδ : δ μ = δ ν := eq_of_iteratedApprox
    (finitePatterns_of_stationaryMixture hμ.1.le Mμ)
    (finitePatterns_of_stationaryMixture hν.1.le Mν)
  exact wiredGibbsEdgeLaw_eq_of_delta_eq resampling hμ hμstat hν hνstat hδ

end ArborealGas
