module

public import VojtaGVF.MarkedFibre
public import VojtaGVF.Selection
import all VojtaGVF.MarkedLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The separated case of (4.1) directly from the moving line bound.
The common pole divisor works for every possible choice in the list,
so there is only one charge per place.
-/

@[expose] public section
noncomputable section
open Polynomial Filter Topology MeasureTheory Module KaehlerDifferential
open scoped ENNReal Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Marked
open Adelic Distribution Joint Charts

variable {M K I B : Type} [Field M] [Field K] [Algebra M K] {x : I → K}
  {p : M[X]} {z : K} {w : AbsoluteValue K ℝ}

variable [CharZero M]

lemma SplitFibre.dlog_polynomial (s : SplitFibre p) (hz : Transcendental M z)
    {g : M[X]} (hg : g ≠ 0) (hd : g ∣ p) :
    ∃ m : M[X], m.natDegree ≤ (s.S.card - 1) * s.R.natDegree ∧
      dlog M (aeval z g) = (aeval z m / aeval z s.E) • D M K z := by
  obtain ⟨m,he,hm⟩ := s.numerator hg hd
  refine ⟨m,hm,?_⟩
  rw [dlog,Derivation.map_aeval,smul_smul,← div_eq_inv_mul]
  have hg' : aeval z g ≠ 0 := fun h => hz ⟨g,hg,h⟩
  have he' : aeval z s.E ≠ 0 := fun h => hz ⟨_,s.E_ne,h⟩
  congr 1
  rw [div_eq_div_iff hg' he',← map_mul,he,map_mul,mul_comm]

lemma SplitFibre.dlog_fraction (s : SplitFibre p) (hz : Transcendental M z)
    {g h : M[X]} (hg : g ≠ 0) (hh : h ≠ 0) (hd : g * h ∣ p) :
    ∃ m : M[X], m.natDegree ≤ (s.S.card - 1) * s.R.natDegree ∧
      dlog M (aeval z g / aeval z h) = (aeval z m / aeval z s.E) • D M K z := by
  obtain ⟨a,ha,ea⟩ := s.dlog_polynomial hz hg ((dvd_mul_right g h).trans hd)
  obtain ⟨b,hb,eb⟩ := s.dlog_polynomial hz hh ((dvd_mul_left h g).trans hd)
  refine ⟨a - b,(natDegree_sub_le ..).trans (max_le ha hb),?_⟩
  rw [dlog_div _ (fun hz' => hz ⟨_,hg,hz'⟩) (fun hz' => hz ⟨_,hh,hz'⟩),
    ea,eb,map_sub,sub_div,sub_smul]

omit [CharZero M] in
lemma SplitFibre.local_bound (s : SplitFibre p)
    (hu : IsNonarchimedean w) (hw : Trivial w M) {m : M[X]}
    (hm : m.natDegree ≤ (s.S.card - 1) * s.R.natDegree)
    (hne : aeval z m / aeval z s.E ≠ 0) :
    Real.log (w (aeval z m / aeval z s.E)) ≤
      divisorDepth w s.E true z - 2 * Marked.size w z := by
  obtain ⟨ha,hb⟩ := div_ne_zero_iff.mp hne
  have h := Real.log_le_log (w.pos ha) ((LineDegree.eval_le hu (trivial_le hw) m z).trans
    (pow_le_pow_right₀ (le_max_left _ _) hm))
  rw [Real.log_pow,← size_eq] at h
  rw [map_div₀,Real.log_div (w.pos ha).ne' (w.pos hb).ne',divisorDepth,
    degreeAt,s.size,Bool.toNat_true,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith

variable [CharZero K] [Fintype I] [DecidableEq I]
  (hx : IsTranscendenceBasis M x) [Fintype B] {f : B → I → K}

/-- One reduced divisor on each line bounds every member of the family.
No norm, point of the degeneration space, or winning chart enters its choice. -/
theorem separated_envelope (hf : ∀ b, relative hx (f b) ≠ 0)
    (hsep : ∀ b i, f b i ∈ IntermediateField.adjoin M {x i}) :
    ∃ r : I → M[X], (∀ i, Squarefree (r i)) ∧
      ∀ w : AbsoluteValue K ℝ, IsNonarchimedean w → Trivial w M → ∀ b,
        Real.log (w (relative hx (f b))) ≤
          total w r (fun _ => true) x - ∑ i, 2 * size w (x i) := by
  choose g h hgh using fun b i => (IntermediateField.mem_adjoin_simple_iff M _).mp (hsep b i)
  have hne (b : B) (i : I) : g b i * h b i ≠ 0 := by
    have he : f b i ≠ 0 := by
      intro hz
      apply hf b
      exact (kaehlerBasis hx).det.map_coord_zero i (by simp [hz,dlog])
    rw [hgh,div_ne_zero_iff] at he
    exact mul_ne_zero (fun e => he.1 (by rw [e,map_zero])) (fun e => he.2 (by rw [e,map_zero]))
  let p : I → M[X] := fun i => ∏ b, g b i * h b i
  let s (i) := Classical.choice (split_fibre (p i)
    (Finset.prod_ne_zero_iff.mpr (fun b _ => hne b i)))
  refine ⟨fun i => (s i).E, fun i => (s i).reduced, fun w hu hw b => ?_⟩
  choose m hm he using fun i => (s i).dlog_fraction (hx.1.transcendental i)
    (left_ne_zero_of_mul (hne b i)) (right_ne_zero_of_mul (hne b i))
    (Finset.dvd_prod_of_mem (fun a => g a i * h a i) (Finset.mem_univ b))
  have heq : relative hx (f b) = ∏ i, (aeval (x i) (m i) / aeval (x i) (s i).E) := by
    unfold relative
    simp_rw [hgh,he,← kaehlerBasis_apply hx]
    rw [AlternatingMap.map_smul_univ, Basis.det_self,smul_eq_mul,mul_one]
  have hn := hf b
  rw [heq,Finset.prod_ne_zero_iff] at hn
  rw [heq,map_prod,Real.log_prod (fun i hi => (w.pos (hn i hi)).ne'),total,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi =>
    (s i).local_bound hu hw (hm i) (hn i hi)

variable [Nonempty I] [Nonempty B] {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : K →+* Ultrafield u (Adelic.Rational ι)}
  [Algebra.EssFiniteType ℚ M] [Algebra.EssFiniteType ℚ K]
  (hh : Tendsto H u atTop)
  (hb : ∀ z, ∃ C, ∀ᶠ n in u, height ((φ z).rep n) ≤ C * H n)
  (hs : ∀ a : M, Tendsto (fun n => height ((φ (algebraMap M K a)).rep n) / H n) u (𝓝 0))

include hh hb hs in
omit [DecidableEq I] in
lemma divisor_excess (L : ArithmeticLimit u H (fun _ => ℚ) φ)
    {r : I → M[X]} (hr : ∀ i, Squarefree (r i)) (hx : IsTranscendenceBasis M x) :
    let D (v : L.V) := total (L.G.abs v) r (fun _ => true) x
    let R (v : L.V) := D v - cutoff (D v) (gap L v) - ∑ i, 2 * size (L.G.abs v) (x i)
    Integrable R L.G.μ ∧ (∫ v, R v ∂L.G.μ) ≤ 0 := by
  have := countableField M
  have h := nonsplit L hs hh hb hx hr (fun _ => true)
  rw [← sub_nonpos,charge_sub] at h
  obtain ⟨hi,hc⟩ := total_integrable L r (fun _ => true) x
  have ht (i : I) : Integrable (fun v => 2 * size (L.G.abs v) (x i)) L.G.μ :=
    (Joint.numberHeight L (Ultrafield.mk_rep (φ (x i)))).1.const_mul _
  have ht' := integrable_finsetSum (Finset.univ : Finset I) (fun i _ => ht i)
  dsimp only
  refine ⟨(hi.sub hc).sub ht',?_⟩
  rw [integral_sub _ ht',integral_finsetSum _ (fun i _ => ht i)]
  · simp_rw [integral_const_mul]
    exact h
  · exact hi.sub hc

include hh hb hs in
/-- The separated case of (4.1), with arbitrary moving coefficients.
The maximum is *inside* the sum over places. The hypothesis on the
cost of S is precisely the one needed in order to take both limits. -/
theorem separated_limit (hf : ∀ b, relative hx (f b) ≠ 0)
    (hsep : ∀ b i, f b i ∈ IntermediateField.adjoin M {x i})
    {X : I → ι → ℚ} (hX : ∀ i, Ultrafield.mk (X i) = φ (x i))
    {J : B → ι → ℚ} (hJ : ∀ b, Ultrafield.mk (J b) = φ (relative hx (f b)))
    (S : ι → Finset (Place ℚ))
    (ho : ∀ᶠ n in u, ∀ w : Place ℚ, w ∉ S n → ∀ i, w.abv (X i n) ≤ 1)
    (hc : ∃ C : ℝ, ∀ᶠ n in u, Charts.price (S n) ≤ C * H n) :
    ∃ a b : ℝ, Tendsto (fun n => (∑ w ∈ S n,
      largest (fun c => Real.log (w.abv (J c n)))) / H n) u (𝓝 a) ∧
      Tendsto (fun n => Charts.price (S n) / H n) u (𝓝 b) ∧ a ≤ b := by
  have := countableField K
  have := countableField M
  obtain ⟨r,hr,he⟩ := separated_envelope hx hf hsep
  obtain ⟨A,hA⟩ := Adelic.construct hh φ hb (fun _ : Unit => charge S) (fun _ => budget S hh hc)
  obtain ⟨c,ic,tc,hgap,hc0⟩ := charge_limit A S (hA ())
  let P := identityExtension φ
  obtain ⟨ig,tg⟩ := max_limit A S P (j := fun b => relative hx (f b)) (J := J) hJ
  obtain ⟨ir,h⟩ := divisor_excess hh hb hs A.asLimit hr hx
  refine ⟨_,_,tg,tc,?_⟩
  rw [← sub_nonpos,← integral_sub ig ic]
  refine le_trans (integral_mono_ae (ig.sub ic) ir ?_) h
  filter_upwards [trivial_ae A.asLimit hs] with v hv
  let D := total (A.abs v) r (fun _ => true) x
  have hd : 0 ≤ D := total_nonneg (A.nonarch v) hv (fun i => (hr i).ne_zero) _ _
  change onFibre A S P (fun b => relative hx (f b)) v - c v ≤
    D - cutoff D (gap A.asLimit v) - ∑ i, 2 * size (A.abs v) (x i)
  unfold onFibre
  by_cases hxS : v ∈ patch u (region S)
  · rw [Set.indicator_of_mem hxS,← hgap v hxS,cutoff_ofReal hd (hc0 v)]
    have hl : largest (fun b => Real.log (P.abs A v (relative hx (f b)))) ≤
        D - ∑ i, 2 * size (A.abs v) (x i) := by
      refine largest_le fun b => ?_
      have hP : P.abs A v (relative hx (f b)) = A.abs v (relative hx (f b)) :=
        P.restrict_abs A v _
      rw [hP]
      exact he _ (A.nonarch v) hv b
    linarith only [hl,min_le_right D (c v)]
  · have ho' (i : I) : size (A.abs v) (x i) = 0 := by
      rw [size,A.log_abs,max_eq_left (outside A S hX ho hxS i)]
    have hw : cutoff D (gap A.asLimit v) ≤ D :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
        (ENNReal.toReal_ofReal hd)
    simp only [Set.indicator_of_notMem hxS,ho',mul_zero,Finset.sum_const_zero,sub_zero]
    exact (sub_nonpos.mpr (hc0 v)).trans (sub_nonneg.mpr hw)

end VojtaGVF.Marked
