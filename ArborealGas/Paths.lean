import ArborealGas.Density

namespace ArborealGas

open MeasureTheory

variable {V : Type*}
variable {Γ Γ' : Type*}

/-- The supremum of all finite subsums. For summable nonnegative weights
this gives the usual sum over all paths. -/
noncomputable def pathSum (weight : Γ → ℝ) : ℝ :=
  sSup (Set.range (fun s : Finset Γ => ∑ a ∈ s, weight a))

/-- The finite subsums defining a path sum are bounded above. -/
def PathSumsBounded (weight : Γ → ℝ) : Prop :=
  BddAbove (Set.range (fun s : Finset Γ => ∑ a ∈ s, weight a))

theorem subsum_le_pathSum {weight : Γ → ℝ} (hb : PathSumsBounded weight)
    (s : Finset Γ) : (∑ a ∈ s, weight a) ≤ pathSum weight :=
  le_csSup hb ⟨s, rfl⟩

private theorem pathSum_le_of_subsums_le {weight : Γ → ℝ} {b : ℝ}
    (h : ∀ s : Finset Γ, (∑ a ∈ s, weight a) ≤ b) : pathSum weight ≤ b := by
  unfold pathSum
  apply csSup_le
  · exact ⟨_, ⟨∅, rfl⟩⟩
  · rintro _ ⟨s, rfl⟩
    exact h s

/-- Countably many disjoint path events exhaust the connection event.
Disjointness may be taken almost surely on the configurations. -/
theorem measureReal_iUnion_eq_pathSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] [Countable Γ]
    (events : Γ → Set Ω) (hm : ∀ γ, MeasurableSet (events γ))
    (hd : Pairwise (Function.onFun (MeasureTheory.AEDisjoint μ) events)) :
    μ.real (⋃ γ, events γ) = pathSum (fun γ => μ.real (events γ)) := by
  have hb : ∀ s : Finset Γ, (∑ γ ∈ s, μ.real (events γ)) ≤ μ.real (⋃ γ, events γ) := by
    intro s
    rw [← measureReal_biUnion_finset₀
      (fun a _ b _ hab => hd hab) (fun γ _ => (hm γ).nullMeasurableSet)]
    exact measureReal_mono (Set.iUnion₂_subset fun γ _ => Set.subset_iUnion events γ)
  have hs : Summable (fun γ => μ.real (events γ)) :=
    summable_of_sum_le (fun _ => measureReal_nonneg) hb
  have hb' : PathSumsBounded (fun γ => μ.real (events γ)) :=
    ⟨μ.real (⋃ γ, events γ), by rintro _ ⟨s, rfl⟩; exact hb s⟩
  rw [measureReal_def, measure_iUnion₀ hd (fun γ => (hm γ).nullMeasurableSet),
    ENNReal.tsum_toReal_eq (fun γ => measure_ne_top μ (events γ))]
  apply le_antisymm
  · exact hs.tsum_le_of_sum_le (subsum_le_pathSum hb')
  · apply pathSum_le_of_subsums_le
    exact fun s => hs.sum_le_tsum s (fun _ _ => measureReal_nonneg)

/-- Take the common field and volume scales for a finite family. The volume
threshold can depend on the chosen positive field. -/
private theorem combineFieldVolumeConditions (s : Finset Γ) (P : Γ → ℝ → ℕ → Prop)
    (hP : ∀ a ∈ s, ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
      ∃ N : ℕ, ∀ n ≥ N, P a h n) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ s, P a h n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, zero_lt_one, fun _ _ _ => ⟨0, by simp⟩⟩
  | @insert a s ha ih =>
      obtain ⟨ηa, hηa, H₁⟩ := hP a (Finset.mem_insert_self a s)
      obtain ⟨ηs, hηs, H₂⟩ :=
        ih (fun b hb => hP b (Finset.mem_insert_of_mem hb))
      refine ⟨min ηa ηs, lt_min hηa hηs, fun h hh hsmall => ?_⟩
      obtain ⟨N₁, A₁⟩ := H₁ h hh (hsmall.trans_le (min_le_left _ _))
      obtain ⟨N₂, A₂⟩ := H₂ h hh (hsmall.trans_le (min_le_right _ _))
      refine ⟨max N₁ N₂, fun n hn b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact A₁ n ((le_max_left _ _).trans hn)
      · exact A₂ n ((le_max_right _ _).trans hn) b hb

/-- A finite family of prescribed paths can be checked on a sufficiently
large torus. Once the finite-set probabilities are identified, the torus
two-point limit bounds all finite subsums and hence the entire path sum. -/
theorem pathSum_le_of_periodic
    {p : ℝ → ℕ → Finset V → ℝ} {δ : Finset V → ℝ}
    (hp : IteratedApprox p δ)
    (sites : Γ → Finset V) (weight : Γ → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (tau : ℝ → ℕ → ℝ) (limit : ℝ)
    (htau : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → ∃ N : ℕ, ∀ n ≥ N, |tau h n - limit| < ε)
    (hfinite : ∀ s : Finset Γ, ∀ h : ℝ, 0 < h → ∃ N : ℕ, ∀ n ≥ N,
      (∑ a ∈ s, weight a * p h n (sites a)) ≤ tau h n) :
    PathSumsBounded (fun a => weight a * δ (sites a)) ∧
      pathSum (fun a => weight a * δ (sites a)) ≤ limit := by
  have hsum : ∀ s : Finset Γ, (∑ a ∈ s, weight a * δ (sites a)) ≤ limit := by
    intro s
    by_contra! hcontra
    let ε : ℝ := ((∑ a ∈ s, weight a * δ (sites a)) - limit) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    let W : ℝ := ∑ a ∈ s, weight a
    have hW : 0 ≤ W := Finset.sum_nonneg (fun a _ => hw a)
    let e : ℝ := ε / (W + 1)
    have hW1 : 0 < W + 1 := by linarith
    have he : 0 < e := div_pos hε hW1
    obtain ⟨η₁, hη₁, H₁⟩ :=
      combineFieldVolumeConditions s (fun a h n => |p h n (sites a) - δ (sites a)| < e)
        (fun a _ => hp (sites a) e he)
    obtain ⟨η₂, hη₂, H₂⟩ := htau ε hε
    let h : ℝ := min η₁ η₂ / 2
    have ηpos : 0 < min η₁ η₂ := lt_min hη₁ hη₂
    have hh : 0 < h := by dsimp [h]; linarith
    have hsmall : h < min η₁ η₂ := by dsimp [h]; linarith
    obtain ⟨N₁, A₁⟩ := H₁ h hh (hsmall.trans_le (min_le_left _ _))
    obtain ⟨N₂, A₂⟩ := H₂ h hh (hsmall.trans_le (min_le_right _ _))
    obtain ⟨N₃, A₃⟩ := hfinite s h hh
    let n := N₁ + N₂ + N₃
    have hn₁ : N₁ ≤ n := by dsimp [n]; omega
    have hn₂ : N₂ ≤ n := by dsimp [n]; omega
    have hn₃ : N₃ ≤ n := by dsimp [n]; omega
    have hδ :
        (∑ a ∈ s, weight a * δ (sites a)) ≤
          (∑ a ∈ s, weight a * p h n (sites a)) + W * e := by
      calc
        _ ≤ ∑ a ∈ s, weight a * (p h n (sites a) + e) := by
          apply Finset.sum_le_sum
          intro a ha
          have hlocal := (abs_lt.mp (A₁ n hn₁ a ha)).1
          exact mul_le_mul_of_nonneg_left (by linarith) (hw a)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, W]
    have hWe : W * e ≤ ε := by
      calc
        W * e ≤ (W + 1) * e :=
          mul_le_mul_of_nonneg_right (by linarith) he.le
        _ = ε := by rw [mul_comm, show e * (W + 1) = ε from
          div_mul_cancel₀ _ hW1.ne']
    have hupper := (abs_lt.mp (A₂ n hn₂)).2
    have ht := A₃ n hn₃
    dsimp [ε] at hupper
    dsimp [ε] at hWe
    linarith
  exact ⟨⟨limit, by rintro _ ⟨s, rfl⟩; exact hsum s⟩,
    pathSum_le_of_subsums_le hsum⟩

variable [DecidableEq V]

/-- Prescribed paths in two distinct finite trees have disjoint vertex sets.
Apply the disjoint-set inequality to each allowed pair and dominate its
finite subsum by the product of the two single-path sums. -/
theorem twoPathSum_le
    (δ : Finset V → ℝ) (hδ : ∀ S, 0 ≤ δ S)
    (hprod : ∀ U W : Finset V, Disjoint U W → δ (U ∪ W) ≤ δ U * δ W)
    (left : Γ → Finset V) (right : Γ' → Finset V)
    (w : Γ → ℝ) (w' : Γ' → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw' : ∀ b, 0 ≤ w' b)
    (hb : PathSumsBounded (fun a => w a * δ (left a)))
    (hb' : PathSumsBounded (fun b => w' b * δ (right b))) :
    (pathSum (fun p : Γ × Γ' =>
        if Disjoint (left p.1) (right p.2)
        then (w p.1 * w' p.2) * δ (left p.1 ∪ right p.2) else 0)) ≤
      pathSum (fun a => w a * δ (left a)) *
        pathSum (fun b => w' b * δ (right b)) := by
  classical
  apply pathSum_le_of_subsums_le
  intro s
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  let f := fun a => w a * δ (left a)
  let g := fun b => w' b * δ (right b)
  have hf : ∀ a, 0 ≤ f a := fun a => mul_nonneg (hw a) (hδ _)
  have hg : ∀ b, 0 ≤ g b := fun b => mul_nonneg (hw' b) (hδ _)
  have hA : 0 ≤ ∑ a ∈ A, f a := Finset.sum_nonneg (fun a _ => hf a)
  have hB : 0 ≤ ∑ b ∈ B, g b := Finset.sum_nonneg (fun b _ => hg b)
  have hrectangle : s ⊆ A ×ˢ B := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_image_of_mem _ hp⟩
  have hsA : (∑ a ∈ A, f a) ≤ pathSum f := subsum_le_pathSum hb A
  have hsB : (∑ b ∈ B, g b) ≤ pathSum g := subsum_le_pathSum hb' B
  calc
    _ ≤ ∑ p ∈ s, f p.1 * g p.2 := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hd
      · dsimp [f, g]
        have H := mul_le_mul_of_nonneg_left (hprod _ _ hd) (mul_nonneg (hw p.1) (hw' p.2))
        simpa only [mul_assoc, mul_left_comm, mul_comm] using H
      · exact mul_nonneg (hf _) (hg _)
    _ ≤ ∑ p ∈ A ×ˢ B, f p.1 * g p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hrectangle (fun p _ _ => mul_nonneg (hf _) (hg _))
    _ = (∑ a ∈ A, f a) * (∑ b ∈ B, g b) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ pathSum f * pathSum g := mul_le_mul hsA hsB hB (hA.trans hsA)

/-- The elementary far-field estimate used in (7). In the application
the triangle inequality gives the first distance bound, and the
second is the far-field condition. -/
theorem powerProduct_le_of_far {r s x : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (htriangle : r ≤ x + s + 1) (hfar : 2 * x < r) (k : ℕ) :
    (1 / (1 + r)) ^ k * (1 / (1 + s)) ^ k ≤
      (3 : ℝ) ^ k * (1 / (1 + r)) ^ (2 * k) := by
  have hposR : 0 < 1 + r := by linarith
  have hposS : 0 < 1 + s := by linarith
  have hratio : 1 / (1 + s) ≤ 3 / (1 + r) := by
    apply (div_le_div_iff₀ hposS hposR).2
    linarith
  have hpow :
      (1 / (1 + s)) ^ k ≤ (3 / (1 + r)) ^ k :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hposS.le) hratio k
  calc
    _ ≤ (1 / (1 + r)) ^ k * (3 / (1 + r)) ^ k :=
      mul_le_mul_of_nonneg_left hpow
        (pow_nonneg (one_div_nonneg.mpr hposR.le) _)
    _ = _ := by
      rw [show (3 : ℝ) / (1 + r) = 3 * (1 / (1 + r)) by ring,
        mul_pow, two_mul k, pow_add]
      ring

end ArborealGas
