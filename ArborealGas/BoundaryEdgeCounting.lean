import ArborealGas.BoundaryCore

/-! # Surface bounds for deleting edges from the box and the torus -/

namespace ArborealGas

open scoped Sym2

/-- The labels of edges whose endpoints are both strictly interior. -/
noncomputable def boxCoreEdges (d m : ℕ) : Finset (Sym2 (Lattice d)) := by
  classical
  exact (boxEdges d m).filter (fun e => ∀ a ∈ e, a ∈ boxInterior d m)

theorem boxCoreEdges_subset_boxEdges (d m : ℕ) : boxCoreEdges d m ⊆ boxEdges d m := by
  classical
  exact Finset.filter_subset _ _

theorem mem_boxCoreEdges {d m : ℕ} {a b : Lattice d} :
    s(a,b) ∈ boxCoreEdges d m ↔
      a ∈ boxInterior d m ∧ b ∈ boxInterior d m ∧ nearestNeighbour a b := by
  classical
  rw [boxCoreEdges, Finset.mem_filter, mem_boxEdges]
  constructor
  · rintro ⟨⟨_, _, hab⟩, h⟩
    exact ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b), hab⟩
  · rintro ⟨ha,hb,hab⟩
    refine ⟨⟨boxInterior_subset_boxSites d m ha, boxInterior_subset_boxSites d m hb,hab⟩, ?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha
    · exact hb

theorem boxCoreEdges_endpoints {d m : ℕ} {e : Sym2 (Lattice d)}
    (he : e ∈ boxCoreEdges d m) {a : Lattice d} (ha : a ∈ e) : a ∈ boxInterior d m := by
  classical
  exact (Finset.mem_filter.mp he).2 a ha

theorem boxEdges_subset_torusBoxEdges (scale : TorusScale) (d n : ℕ) :
    boxEdges d (scale.side n) ⊆ torusBoxEdges scale d n := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha,hb,i,hi,hoes⟩ := mem_boxEdges.mp he
    refine (mem_torusBoxEdges scale n).mpr ⟨ha,hb,?_,i,?_,?_⟩
    · intro heq
      have he := torusSite_injOn_boxSites scale n ha hb heq
      rw [he, sub_self] at hi
      omega
    · rcases Int.natAbs_eq_iff.mp hi with h | h
      · left
        change (a i : ZMod (scale.side n)) - (b i : ZMod (scale.side n)) = 1
        change a i - b i = (1 : ℤ) at h
        rw [← Int.cast_sub, h, Int.cast_one]
      · right
        change (b i : ZMod (scale.side n)) - (a i : ZMod (scale.side n)) = 1
        rw [← Int.cast_sub, show b i - a i = (1 : ℤ) by omega, Int.cast_one]
    · intro j hj
      simp [torusSite, hoes j hj]

/-- Torus bulk labels with both lattice representatives strictly interior. -/
noncomputable def torusBoxCoreEdges (scale : TorusScale) (d n : ℕ) :
    Finset (Sym2 (Lattice d)) := by
  classical
  exact (torusBoxEdges scale d n).filter (fun e => ∀ a ∈ e, a ∈ boxInterior d (scale.side n))

theorem torusBoxCoreEdges_eq (scale : TorusScale) (d n : ℕ) :
    torusBoxCoreEdges scale d n = boxCoreEdges d (scale.side n) := by
  classical
  unfold torusBoxCoreEdges
  ext e
  constructor
  · intro he
    obtain ⟨he,hint⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, hb, hab⟩ := (mem_torusBoxEdges scale n).mp he
      have ha := hint a (Sym2.mem_mk_left a b)
      exact mem_boxCoreEdges.mpr ⟨ha, hint b (Sym2.mem_mk_right a b),
        (torus_adj_iff_of_mem_boxInterior scale n ha hb).mp hab⟩
  · intro he
    exact Finset.mem_filter.mpr ⟨boxEdges_subset_torusBoxEdges scale d n
      (boxCoreEdges_subset_boxEdges d _ he), fun _ ha => boxCoreEdges_endpoints he ha⟩

/-- The projection of edge labels from the fundamental cube is injective
even on the torus seam, because both endpoints have canonical representatives. -/
theorem torusBoxEdgeMap_injOn (scale : TorusScale) (d n : ℕ) :
    Set.InjOn (Sym2.map (torusSite scale (d := d) n)) (↑(torusBoxEdges scale d n)) := by
  intro e he f hf h
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c z =>
      obtain ⟨ha,hb,_⟩ := (mem_torusBoxEdges scale n).mp he
      obtain ⟨hc,hz,_⟩ := (mem_torusBoxEdges scale n).mp hf
      change s(torusSite scale n a, torusSite scale n b) =
        s(torusSite scale n c, torusSite scale n z) at h
      simp only [Sym2.mk_eq_mk_iff, Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨hac,hbz⟩ | ⟨haz,hbc⟩
      · rw [torusSite_injOn_boxSites scale n ha hc hac, torusSite_injOn_boxSites scale n hb hz hbz]
      · rw [torusSite_injOn_boxSites scale n ha hz haz, torusSite_injOn_boxSites scale n hb hc hbc]
        exact Sym2.eq_swap

open Classical in
theorem image_torusBoxEdges (scale : TorusScale) (d n : ℕ) :
    (torusBoxEdges scale d n).image (Sym2.map (torusSite scale (d := d) n)) =
      (torusGraph scale d n).edgeFinset := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    induction f using Sym2.ind with
    | _ a b =>
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr
        ((mem_torusBoxEdges scale n).mp hf).2.2)
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      let x := torusRepresentative scale n a
      let y := torusRepresentative scale n b
      have hx : torusSite scale n x = a := torusSite_representative scale n a
      have hy : torusSite scale n y = b := torusSite_representative scale n b
      have hab := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
      refine Finset.mem_image.mpr ⟨s(x,y), (mem_torusBoxEdges scale n).mpr
        ⟨torusRepresentative_mem_boxSites scale n a, torusRepresentative_mem_boxSites scale n b, ?_⟩, ?_⟩
      · rwa [hx,hy]
      · change s(torusSite scale n x, torusSite scale n y) = s(a,b)
        rw [hx,hy]

private def torusStep (scale : TorusScale) {d : ℕ} (n : ℕ) (x : TorusSite scale d n)
    (step : Fin d × Bool) : TorusSite scale d n :=
  Function.update x step.1 (x step.1 + if step.2 then 1 else -1)

private theorem exists_torusStep_of_adj (scale : TorusScale) {d : ℕ} (n : ℕ)
    {x y : TorusSite scale d n} (h : (torusGraph scale d n).Adj x y) :
    ∃ step, torusStep scale n x step = y := by
  obtain ⟨_,i,hi,hrest⟩ := h
  rcases hi with hi | hi
  · refine ⟨(i,false), funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [torusStep, Function.update_self, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
      rw [sub_eq_iff_eq_add]
      simpa [add_comm] using sub_eq_iff_eq_add.mp hi
    · simpa [torusStep, Function.update_of_ne hj] using hrest j hj
  · refine ⟨(i,true), funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [torusStep, Function.update_self, if_true]
      simpa [add_comm] using (sub_eq_iff_eq_add.mp hi).symm
    · simpa [torusStep, Function.update_of_ne hj] using hrest j hj

/-- At most `2d` bulk edges need be charged to each deleted boundary site. -/
theorem card_torusBoxEdges_sdiff_boxCoreEdges_le (scale : TorusScale) (d n : ℕ) :
    (torusBoxEdges scale d n \ boxCoreEdges d (scale.side n)).card ≤
      (2 * d) * (boxBoundary d (scale.side n)).card := by
  classical
  let possible := boxBoundary d (scale.side n) ×ˢ (Finset.univ : Finset (Fin d × Bool))
  let edgeOf (xstep : Lattice d × (Fin d × Bool)) : Sym2 (Lattice d) :=
    s(xstep.1, torusRepresentative scale n (torusStep scale n
      (torusSite scale n xstep.1) xstep.2))
  have hincident {a b : Lattice d} (ha : a ∈ boxBoundary d (scale.side n))
      (hb : b ∈ boxSites d (scale.side n))
      (hab : (torusGraph scale d n).Adj (torusSite scale n a) (torusSite scale n b)) :
      s(a,b) ∈ possible.image edgeOf := by
    obtain ⟨step,hstep⟩ := exists_torusStep_of_adj scale n hab
    refine Finset.mem_image.mpr ⟨(a,step), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
    dsimp only [edgeOf]
    rw [hstep, torusRepresentative_site_of_mem scale n hb]
  have hsub : torusBoxEdges scale d n \ boxCoreEdges d (scale.side n) ⊆
      possible.image edgeOf := by
    intro e he
    obtain ⟨he,hex⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,hab⟩ := (mem_torusBoxEdges scale n).mp he
      by_cases hai : a ∈ boxInterior d (scale.side n)
      · have hbi : b ∉ boxInterior d (scale.side n) := fun hbi => hex
          (mem_boxCoreEdges.mpr ⟨hai,hbi,(torus_adj_iff_of_mem_boxInterior scale n hai hb).mp hab⟩)
        rw [Sym2.eq_swap]
        exact hincident (Finset.mem_sdiff.mpr ⟨hb,hbi⟩) ha ((torusGraph scale d n).symm hab)
      · exact hincident (Finset.mem_sdiff.mpr ⟨ha,hai⟩) hb hab
  calc
    _ ≤ (possible.image edgeOf).card := Finset.card_le_card hsub
    _ ≤ possible.card := Finset.card_image_le
    _ = _ := by simp [possible, mul_comm]

theorem card_boxEdges_sdiff_boxCoreEdges_le (scale : TorusScale) (d n : ℕ) :
    (boxEdges d (scale.side n) \ boxCoreEdges d (scale.side n)).card ≤
      (2 * d) * (boxBoundary d (scale.side n)).card := by
  refine (Finset.card_le_card (show boxEdges d (scale.side n) \ boxCoreEdges d (scale.side n) ⊆
      torusBoxEdges scale d n \ boxCoreEdges d (scale.side n) from ?_)).trans
    (card_torusBoxEdges_sdiff_boxCoreEdges_le scale d n)
  intro e he
  obtain ⟨hbox, hcore⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨boxEdges_subset_torusBoxEdges scale d n hbox, hcore⟩

open Classical in
theorem card_torus_edges_sdiff_projected_box_core_le (scale : TorusScale) (d n : ℕ) :
    ((torusGraph scale d n).edgeFinset \ (boxCoreEdges d (scale.side n)).image
      (Sym2.map (torusSite scale (d := d) n))).card ≤
      (2 * d) * (boxBoundary d (scale.side n)).card := by
  rw [← image_torusBoxEdges]
  have himage : (torusBoxEdges scale d n).image (Sym2.map (torusSite scale (d := d) n)) \
      (boxCoreEdges d (scale.side n)).image (Sym2.map (torusSite scale (d := d) n)) ⊆
      (torusBoxEdges scale d n \ boxCoreEdges d (scale.side n)).image
        (Sym2.map (torusSite scale (d := d) n)) := by
    intro e he
    obtain ⟨hin, hnot⟩ := Finset.mem_sdiff.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hin
    exact Finset.mem_image.mpr ⟨f, Finset.mem_sdiff.mpr
      ⟨hf, fun h => hnot (Finset.mem_image_of_mem _ h)⟩, rfl⟩
  exact (Finset.card_le_card himage).trans (Finset.card_image_le.trans
    (card_torusBoxEdges_sdiff_boxCoreEdges_le scale d n))

end ArborealGas
