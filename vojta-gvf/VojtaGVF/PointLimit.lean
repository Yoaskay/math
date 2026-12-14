module

public import VojtaGVF.BoundaryModel
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import Mathlib.Tactic.Linarith

/-!
Equation (9.4) in the notation of Theorem A. The bundle heights,
the field of definition and the integral model here may be the same as
in the global inequality. The proof starts from the spectral formula.
-/

@[expose] public section
noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry MeasureTheory
open OAI.NumberTheory.Vojta Comparison
open OAI.NumberTheory.Vojta.Geometry (logCanonical logDiscr IsWeil)
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge (generic_avoid)
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

namespace VojtaGVF.BoundaryModel
open Distribution Adelic
variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
  [IsProper π] [IsIntegral X] {u : Ultrafilter ι} {H : ι → ℝ}
  {D : X.IdealSheafData} (hD : HasNormalCrossings D)
  {A : X.Modules} (hA : IsLine A) (b : Big π A)
  {f g : AlgPt π → ℝ} (wf : Weil (logCanonicalBundle π D) f) (wg : Weil A g)
  {x : ι → AlgPt π} (P : ∀ i, FieldOfDefinition (x i))

/-- The lifts use the actual minimal fields of definition. -/
abbrev lifts (i : ι) : X.pt (P i).F := schemePoint (P i).desc

lemma lifts_tendsto {p : Filter ι} (hx : Tendsto (fun i => supp (x i).val) p (𝓝 (genericPoint X))) :
    Tendsto (fun i => (lifts P i).support) p (𝓝 (genericPoint X)) :=
  hx.congr fun i => (support_desc (x i) (P i)).symm

private lemma near_lifts {L : X.Line} {T : X.Modules} {v : AlgPt π → ℝ}
    (hl : Represents L T) (w : Weil T v) :
    ∃ w' : X → ℝ, IsWeil L w' ∧ ∃ C : ℝ, ∀ i, |v (x i) - w' (lifts P i).support| ≤ C := by
  obtain ⟨w',hw,C,hC⟩ := (hl.weil.mp w).near
  refine ⟨w',hw,C,fun i => ?_⟩
  change |v (x i) - w' (supp (P i).desc.val)| ≤ C
  rw [support_desc]
  exact hC (points (x i))

omit [IsProper π] [IsIntegral X] in
lemma absolute_degree {r : ℕ} (i : ι) (hd : Module.finrank K (P i).F ≤ r) :
    Module.finrank ℚ (P i).F ≤ Module.finrank ℚ K * r := by
  rw [← Module.finrank_mul_finrank ℚ K (P i).F]
  exact Nat.mul_le_mul_left _ hd

include hA b wg in
private lemma big_lifts {p : Filter ι} (hh : Tendsto H p atTop)
    (hg : ∃ c : ℝ, ∀ᶠ i in p, g (x i) ≤ c * H i) :
    ∃ (L : X.Line) (g' : X → ℝ), Geometry.Big L ∧ IsWeil L g' ∧
      ∃ c : ℝ, ∀ᶠ i in p, g' (lifts P i).support ≤ c * H i := by
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨g',hg',C,hC⟩ := near_lifts P hL wg
  obtain ⟨c,hc⟩ := hg
  refine ⟨L,g',(hL.big_iff π).mp b,hg',c+1,?_⟩
  filter_upwards [hc,hh.eventually (eventually_ge_atTop C)] with i hi hi'
  linarith only [(abs_le.mp (hC i)).1,hi,hi']

omit [IsIntegral X] in
/-- A single spectral integral works for all fixed counting models. -/
theorem count_limit (M : CountingModel π) {a : ℝ} (hh : Tendsto H u atTop)
    (hav : ∀ᶠ i in u, supp (x i).val ∉ D.support)
    (ht : Tendsto (fun i => (model M).count D.support (lifts P i) / H i) u (𝓝 a))
    (N : CountingModel π) (B : Set N.Y) (hB : IsClosed B) (e : N.j ⁻¹' B = D.support) :
    Tendsto (fun i => count N B (P i).desc / H i) u (𝓝 a) := by
  obtain ⟨C,hC⟩ := Geometry.heightCertificate.change_count (model N) (model M) D.support.isClosed
  obtain ⟨c,hc⟩ := compare N B hB e
  refine Model.normalize_error hh ht (C := c+C) ?_
  filter_upwards [hav] with i hi
  have he : supp (P i).desc.val ∉ D.support := by rwa [support_desc]
  have h := hc (P i).desc he
  rw [count_eq] at h
  exact (abs_sub_le _ ((model N).count D.support (lifts P i)) _).trans
    (add_le_add ((abs_of_nonneg h.1).trans_le h.2) (hC (lifts P i) he))

variable [Smooth π]

include hD hA b wf wg in
/-- The integrals of (9.4) for algebraic points, with coefficient one.
The same functions a, l, k and the same measure work for every fixed model N,
every closed B inducing D on the generic fibre, and both the absolute (δ = 0)
and relative (δ = d(K)) conventions for the discriminant. -/
theorem spectral_formula (M : CountingModel π)
    (hx : Tendsto (fun i => supp (x i).val) u (𝓝 (genericPoint X)))
    (hh : Tendsto H u atTop) {r : ℕ} (hd : ∀ i, Module.finrank K (P i).F ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i) ≤ c * H i)
    (hdisc : ∃ C : ℝ, ∀ᶠ i in u, normalizedLogDiscriminant (P i).F ≤ C * H i) :
    let hy := lifts_tendsto P hx
    ∃ _ : Countable X.Fn, ∃ S : System u H (Model.genericMap hy), ∃ f' a l k,
      Model.Formula hy S (model M) D.support (logCanonical π D.support) f' a l k ∧
      Tendsto (fun i => f (x i) / H i) u (𝓝 (∫ v, a v ∂S.D.μ)) ∧
      ∀ (N : CountingModel π) (B : Set N.Y), IsClosed B → N.j ⁻¹' B = D.support →
        Tendsto (fun i => count N B (P i).desc / H i) u
          (𝓝 (∫ v, Model.truncated hy S l v ∂S.D.μ)) ∧
        ∀ δ : ℝ, Tendsto (fun i =>
          (normalizedLogDiscriminant (P i).F - δ + count N B (P i).desc) / H i) u
          (𝓝 (∫ v, Model.ramification hy S k v + Model.truncated hy S l v ∂S.D.μ)) := by
  let hy := lifts_tendsto P hx
  have nc := ((normalCrossings_iff π D).mp hD).1
  obtain ⟨f',hf',C,hC⟩ := near_lifts P (represents_logCanonicalBundle π hD) wf
  obtain ⟨_,_,b',hg',ht⟩ := big_lifts hA b wg P hh hg
  obtain ⟨c,S,a,l,k,h⟩ :=
    Model.formula hy (model M) nc hf' b' hg' hh (fun i => absolute_degree P i (hd i)) ht hdisc
  refine ⟨c,S,f',a,l,k,h,Model.normalize_error hh h.lhs (C := C) (.of_forall hC),?_⟩
  intro N B hB e
  have hav := generic_avoid nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have hc := count_limit P M hh (hx.eventually (nc.isClosed.isOpen_compl.mem_nhds hav))
    h.boundary.total N B hB e
  refine ⟨hc,fun δ => ?_⟩
  have hd' := h.disc.sub ((tendsto_const_nhds (x := δ)).div_atTop hh)
  rw [sub_zero] at hd'
  have := S.D.finite
  have hm := h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := S.D.μ)
  rw [integral_add hm h.boundary.integrable]
  refine (hd'.add hc).congr fun i => ?_
  rw [add_div,sub_div]
  rfl

include hD hA b wf wg in
/-- Proposition 9.1 for any filter. The argument does not need a growth
condition on the discriminant or the final inequality on algebraic points. -/
theorem asymptotic (M : CountingModel π) {r : ℕ} {l : Filter ι} (hh : Tendsto H l atTop)
    (hx : Tendsto (fun i => supp (x i).val) l (𝓝 (genericPoint X)))
    (hdeg : ∀ᶠ i in l, Module.finrank K (P i).F ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in l, g (x i) ≤ c * H i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (f (x i) - OAI.NumberTheory.Vojta.count M D.support (P i).desc -
      normalizedLogDiscriminant (P i).F) / H i ≤ δ := by
  obtain ⟨f',hf',C,hC⟩ := near_lifts P (represents_logCanonicalBundle π hD) wf
  obtain ⟨_,_,b',hg',ht⟩ := big_lifts hA b wg P hh hg
  have hu := Model.upper (model M) ((normalCrossings_iff π D).mp hD).1 hf' b' hg'
    (lifts_tendsto P hx) hh (hdeg.mono (absolute_degree P)) ht (half_pos hδ)
  filter_upwards [hu,hh.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x := C)).div_atTop hh).eventually (gt_mem_nhds (half_pos hδ))]
    with i hi hp hi'
  rw [count_eq]
  change (f (x i) - (model M).count D.support (lifts P i) - logDiscr (P i).F) / H i ≤ δ
  rw [div_le_iff₀ hp]
  linarith only [(abs_le.mp (hC i)).2, (div_le_iff₀ hp).mp hi, (div_lt_iff₀ hp).mp hi']

include hD hA b wf wg in
theorem asymptotic_limsup (M : CountingModel π) {r : ℕ} {l : Filter ι} (hh : Tendsto H l atTop)
    (hx : Tendsto (fun i => supp (x i).val) l (𝓝 (genericPoint X)))
    (hdeg : ∀ᶠ i in l, Module.finrank K (P i).F ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in l, g (x i) ≤ c * H i) :
    limsup (fun i => ((f (x i) - OAI.NumberTheory.Vojta.count M D.support (P i).desc -
      normalizedLogDiscriminant (P i).F) / H i : ℝ) : ι → EReal) l ≤ 0 :=
  Model.limsup_nonpos fun _ hδ => asymptotic hD hA b wf wg P M hh hx hdeg hg hδ

include hD hA b wf wg in
/-- Vertical components of the model can be included without changing the bound. -/
theorem vertical_limsup (M : CountingModel π) (B : Set M.Y) (hB : IsClosed B)
    (e : M.j ⁻¹' B = D.support) (d : ℝ) {r : ℕ} {l : Filter ι} (hh : Tendsto H l atTop)
    (hx : Tendsto (fun i => supp (x i).val) l (𝓝 (genericPoint X)))
    (hdeg : ∀ᶠ i in l, Module.finrank K (P i).F ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in l, g (x i) ≤ c * H i) :
    limsup (fun i => ((f (x i) - count M B (P i).desc -
      (normalizedLogDiscriminant (P i).F - d)) / H i : ℝ) : ι → EReal) l ≤ 0 := by
  refine Model.limsup_nonpos fun δ hδ => ?_
  have nc := ((normalCrossings_iff π D).mp hD).1
  have hav := generic_avoid nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have hu := asymptotic hD hA b wf wg P M hh hx hdeg hg (half_pos hδ)
  filter_upwards [hu,hh.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x := d)).div_atTop hh).eventually (gt_mem_nhds (half_pos hδ)),
    hx.eventually (nc.isClosed.isOpen_compl.mem_nhds hav)] with i hi hp hi' hx'
  apply (div_le_iff₀ hp).mpr
  linarith only [count_le M B hB e (x i) (P i) hx', (div_le_iff₀ hp).mp hi, (div_lt_iff₀ hp).mp hi']

end VojtaGVF.BoundaryModel
