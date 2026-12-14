module

public import VojtaGVF.Realization
public import VojtaGVF.Elimination
public import VojtaGVF.Marked
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.Vojta.Geometry.Height.Center
import all OAI.NumberTheory.Vojta.Unbounded.Switch.Compactness

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Charts

section Domination
open Filter Topology Module KaehlerDifferential
open Marked Adelic Distribution

variable {M E K I : Type} [Field M] [Field E] [Field K] [Algebra M E] [Algebra E K]
  [Algebra M K] [IsScalarTower M E K] [CharZero E] [CharZero K] [Algebra.IsAlgebraic E K]
  [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)

omit [Algebra.IsAlgebraic E K] in
/-- Compatibility under a simultaneous change of coefficients and of
function fields, whenever the same coordinates are a basis on each side. -/
theorem relative_square {N : Type} [Field N] [Algebra M N] [Algebra N K]
    [IsScalarTower M N K] (hz : IsTranscendenceBasis N (algebraMap E K ∘ x)) (y : I → E) :
    relative hz (algebraMap E K ∘ y) =
      algebraMap E K (relative hx y) := by
  let b := kaehlerBasis hx
  let b' := kaehlerBasis hz
  have hr (a : E) : dlog N (algebraMap E K a) =
      b'.equivFun.symm (fun i => algebraMap E K (b.repr (dlog M a) i)) := by
    have dp : dlog N (algebraMap E K a) = KaehlerDifferential.map M N E K (dlog M a) := by
      rw [dlog,dlog,map_smul,map_D,← map_inv₀,IsScalarTower.algebraMap_smul]
    rw [dp,Basis.equivFun_symm_apply]
    have h := congrArg (KaehlerDifferential.map M N E K) (b.sum_repr (dlog M a))
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul,IsScalarTower.algebraMap_smul]
    simp only [b, b', kaehlerBasis_apply,map_D,Function.comp_apply]
  change b'.det (fun i => dlog N (algebraMap E K (y i))) = algebraMap E K (b.det _)
  rw [Basis.det_apply,Basis.det_apply,RingHom.map_det]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply,hr,← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem relative_map (y : I → E) :
    relative (hx.algebraMap_comp (A := K)) (algebraMap E K ∘ y) =
      algebraMap E K (relative hx y) := relative_square hx hx.algebraMap_comp y

omit [Field E] [Algebra E K] [CharZero E] [CharZero K] [Algebra.IsAlgebraic E K] in
private theorem extract {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    {U : Type} [AddCommGroup U] [Module K U] (f : MultilinearMap K (fun _ : I => U) K)
    (e : E → U) (a : I → U)
    (ha : ∀ i, a i ∈ Submodule.span
      w.valuationSubring (Set.range e))
    (hp : 0 < w (f a)) :
    ∃ y : I → E, w (f a) ≤ w (f (e ∘ y)) := by
  classical
  rw [← Set.image_univ] at ha
  choose t _ c hc using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (ha i)
  change ∀ i, ∑ j, (c i j : K) • e j = a i at hc
  let q (r : ∀ i, t i) := f (fun i => (c i (r i) : K) • e (r i))
  have he : f a = ∑ r, q r := by rw [← funext hc, f.map_sum]
  by_contra! h
  have hi : w (∑ r, q r) < w (f a) := by
    apply w.map_sum_lt hp.ne'
    intro r _
    refine lt_of_le_of_lt ?_ (h fun i => r i)
    unfold q
    rw [f.map_smul_univ,smul_eq_mul,map_mul,map_prod]
    exact mul_le_of_le_one_left' (Finset.prod_le_one fun _ _ => (c _ _).property)
  exact hi.ne (congrArg w he.symm)

omit [Algebra M E] [IsScalarTower M E K] in
/-- An arbitrary valuation containing ℚ need not be trivial on M. Apply
the isometry before killing the differentials of M. -/
theorem relative_span (O : ValuationSubring K) (hQ : ∀ q, algebraMap ℚ K q ∈ O)
    (a : K) :
    dlog M a ∈ Submodule.span O (Set.range (fun b => dlog M (algebraMap E K b))) := by
  have : CharZero M := CharZero.of_module K
  let p := (KaehlerDifferential.map ℚ M K K).restrictScalars O
  have hp (a : K) : p (dlog ℚ a) = dlog M a := by
    simp only [p,LinearMap.restrictScalars_apply,dlog,map_smul,map_D]
    rfl
  have h := dlogIsometry.restrict ℚ E O hQ _ (dlog_mem ℚ O a)
    (by rw [span_dlog_of_algebraic]; trivial)
  rw [← hp]
  apply Submodule.span_mono _ (Submodule.apply_mem_span_image_of_mem_span p h)
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  exact ⟨b,(hp _).symm⟩

/-- Valuative comparison over an arbitrary (possibly nontrivially
valued) coefficient field, including higher-rank valuations. -/
theorem valuative {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (hQ : ∀ q, w (algebraMap ℚ K q) ≤ 1)
    (f : I → K) (hf : relative hx.algebraMap_comp f ≠ 0) :
    ∃ y : I → E, (relative hx y ≠ 0 ∧ ∃ n, Bonus.Word M n x y) ∧
      w (relative hx.algebraMap_comp f) ≤ w (algebraMap E K (relative hx y)) := by
  obtain ⟨y,hy⟩ := extract w (kaehlerBasis hx.algebraMap_comp).det.toMultilinearMap
    (fun a => dlog M (algebraMap E K a)) (fun i => dlog M (f i))
    (fun i => relative_span w.valuationSubring hQ (f i)) (w.pos_iff.mpr hf)
  change w (relative hx.algebraMap_comp f) ≤
    w (relative hx.algebraMap_comp (algebraMap E K ∘ y)) at hy
  rw [relative_map hx] at hy
  classical
  let v := w.comap (algebraMap E K)
  have hv (q : ℚ) : v (algebraMap ℚ E q) ≤ 1 := by
    change w (algebraMap E K (algebraMap ℚ E q)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact hQ q
  obtain ⟨z,n,hz,hd⟩ := Bonus.word_at hx v hv (Finset.univ.image y)
  exact ⟨z,⟨hz.relative_ne hx,n,hz⟩,hy.trans
    (hd y fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Local domination in residue characteristic zero. The candidate chart
is over E, even when the given one is only defined over an extension K. -/
theorem dominate (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (hM : ∀ a : M, w (algebraMap M K a) ≤ 1)
    (f : I → K) (hf : relative hx.algebraMap_comp f ≠ 0) :
    ∃ y : I → E, relative hx y ≠ 0 ∧
      w (relative hx.algebraMap_comp f) ≤ w (algebraMap E K (relative hx y)) := by
  have : CharZero M := CharZero.of_module K
  obtain ⟨y,⟨hy,_⟩,he⟩ := valuative hx (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw)
    (fun q => by rw [IsScalarTower.algebraMap_apply ℚ M K]; exact hM _) f hf
  exact ⟨y,hy,he⟩

/-- A chart over the ground function field. -/
abbrev BaseChart := {y : I → E // relative hx y ≠ 0}

def anchor : BaseChart hx :=
  ⟨x, by rw [relative_self hx]; exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (hx.1.ne_zero i)⟩

theorem BaseChart.nonzero (y : BaseChart hx) (i : I) : y.val i ≠ 0 := by
  intro he
  exact y.property ((kaehlerBasis hx).det.map_coord_zero i (by simp [he]))

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (Adelic.Rational ι)}
  (A : System u H φ) (P : Extension φ K F)
local notation "V" => Fibre u (Adelic.Rational ι)

def Ground (A : System u H φ) (M : Type) [Field M] [Algebra M E] : Set V :=
  ⋂ a : M, {v | A.log (algebraMap M E a) v = 0}

omit [CharZero E] in
theorem ground_ae [Countable E] (hM : ∀ a : M, φ (algebraMap M E a) ∈ Sequences.small A.growth) :
    ∀ᵐ v ∂A.D.μ, v ∈ Ground A M := by
  filter_upwards [A.units] with v hv
  refine Set.mem_iInter.mpr fun a => ?_
  change A.log (algebraMap M E a) v = 0
  rw [← A.log_abs]
  by_cases h : a = 0
  · simp [h]
  rw [hv _ ((map_ne_zero _).mpr h) (hM a),Real.log_one]

omit [CharZero E] in
lemma ground_unit {v : V} (hv : v ∈ Ground A M) {a : M} (ha : a ≠ 0) :
    A.abs v (algebraMap M E a) = 1 := by
  have h : A.log (algebraMap M E a) v = 0 := Set.mem_iInter.mp hv a
  rw [← Real.exp_log ((A.abs v).pos ((map_ne_zero _).mpr ha)),A.log_abs,h,Real.exp_zero]

/-- A *finite* list suffices up to an arbitrarily small uniform logarithmic
error on the entire closed locus where the coefficient field is trivial. -/
theorem finite_domination {B : Type} [Fintype B] (f : B → I → K)
    (hf : ∀ b, relative hx.algebraMap_comp (f b) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (BaseChart hx), anchor hx ∈ t ∧
      ∀ v ∈ Ground A M, ∀ b, ∃ y ∈ t,
        Real.log (P.abs A v (relative hx.algebraMap_comp (f b))) <
          A.log (relative hx y.val) v + δ := by
  classical
  have hc : IsCompact (Ground A M) :=
    (isClosed_iInter fun a => isClosed_eq (A.log _).continuous continuous_const).isCompact
  let U (b : B) (y : BaseChart hx) : Set V :=
    {v | Real.log (P.abs A v (relative hx.algebraMap_comp (f b))) <
      A.log (relative hx y.val) v + δ}
  have cover (b : B) : Ground A M ⊆ ⋃ y, U b y := by
    intro v hv
    have h : ∀ a : M, P.abs A v (algebraMap M K a) ≤ 1 := by
      intro a
      rw [IsScalarTower.algebraMap_apply M E K,Extension.restrict_abs]
      by_cases ha : a = 0
      · simp [ha]
      exact (ground_unit A hv ha).le
    obtain ⟨y,hy,he⟩ := dominate hx (P.abs A v) (P.nonarch A v) h (f b) (hf b)
    have hl := Real.log_le_log ((P.abs A v).pos (hf b)) he
    rw [Extension.restrict_log] at hl
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hl.trans_lt (lt_add_of_pos_right _ hδ)⟩
  choose t ht using fun b => hc.elim_finite_subcover (U b)
    (fun y => isOpen_lt (P.continuous_log A _) ((A.log _).continuous.add continuous_const)) (cover b)
  refine ⟨insert (anchor hx) (Finset.univ.biUnion t),Finset.mem_insert_self ..,fun v hv b => ?_⟩
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (ht b hv)
  exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hy⟩),he⟩

end Domination

section Relative
open Filter Topology Module MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Marked Adelic Distribution Joint

variable {ι M E I : Type} [Field M] [Field E] [Algebra M E] [CharZero E]
  [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (Adelic.Rational ι)}
  (A : System u H φ) [Countable E]
local notation "V" => Fibre u (Adelic.Rational ι)

/-- Net local contribution of a relative chart. -/
def score (v : V) (y : BaseChart hx) :=
  A.log (relative hx y.val) v -
    cutoff (amplitude fun i => A.log (y.val i) v) (gap A.asLimit v)

/-- At a place where all input coordinates are integral the chart
dlog x has sufficient numerator to absorb its entire charge. -/
theorem anchor_nonneg {v : V} (hv : ∀ i, A.log (x i) v ≤ 0) :
    0 ≤ score hx A v (anchor hx) := by
  apply sub_nonneg.mpr
  change cutoff (amplitude fun i => A.log (x i) v) (gap A.asLimit v) ≤ A.log (relative hx x) v
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := amplitude fun i => A.log (x i) v))
    (min_le_left _ (gap A.asLimit v))
  rw [ENNReal.toReal_ofReal (amplitude_nonneg _)] at h
  refine h.trans ((amplitude_le_sum _).trans ?_)
  rw [relative_self hx, ← A.log_abs,map_prod,Real.log_prod]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_of_nonpos (hv i),map_inv₀,Real.log_inv,A.log_abs]
  · exact fun i _ => ((A.abs v).pos (inv_ne_zero (hx.1.ne_zero i))).ne'

omit [DecidableEq I] in
private lemma drop_coefficients {T : Type} [Fintype T] (f : I → ℝ) :
    amplitude (Sum.elim f (fun _ : T => 0)) = amplitude f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    rintro (_|i|j) _
    · exact amplitude_nonneg _
    · exact le_amplitude f i
    · simpa using amplitude_nonneg f
  · refine Finset.sup'_le _ _ ?_
    rintro (_|i) _
    · exact amplitude_nonneg _
    · exact le_amplitude (Sum.elim f (fun _ : T => 0)) (.inl i)

variable [CharZero M] [Algebra.EssFiniteType ℚ M] [Algebra.EssFiniteType ℚ E]

/-- The absolute Jacobian estimate applied to dx and the coefficient
basis dt. The two contributions of t disappear simultaneously on Ground. -/
theorem relative_bound (hb : ∀ a, ∃ C, ∀ᶠ i in u, height ((φ a).rep i) ≤ C * H i)
    (hM : ∀ a : M, φ (algebraMap M E a) ∈ Sequences.small A.growth)
    {d : V → ℝ} (hd : Integrable d A.D.μ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ s : Finset (BaseChart hx), anchor hx ∈ s ∧
      ∀ v ∈ Ground A M, ∃ y ∈ s, d v ≤ score hx A v y + δ) :
    (∫ v, d v ∂A.D.μ) ≤ 0 := by
  classical
  have := A.D.finite
  have lim : Tendsto (fun δ : ℝ => A.D.μ.real Set.univ * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id'.mpr (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul
      (A.D.μ.real Set.univ))
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨s,hs,hs'⟩ := h δ hδ
  have : Nonempty s := ⟨⟨anchor hx,hs⟩⟩
  obtain ⟨T,hT,t,ht⟩ := finite_basis M
  let f (a : s) := Sum.elim a.val.val (algebraMap M E ∘ t)
  let j (a : s) := relative hx a.val.val * ∏ k, (algebraMap M E (t k))⁻¹
  have nt (k : T) := (map_ne_zero (algebraMap M E)).mpr (ht.1.ne_zero k)
  have nf (a : s) (i) : f a i ≠ 0 := by
    rcases i with i|k
    · exact BaseChart.nonzero hx a.val i
    · exact nt k
  have nj (a : s) : j a ≠ 0 :=
    mul_ne_zero a.val.property (Finset.prod_ne_zero_iff.mpr fun k _ => inv_ne_zero (nt k))
  obtain ⟨hi,hu⟩ := bestRational A.asLimit A.growth hb
    (mixedBasis ht hx) f nf j (fun _ => (mixed_det ht hx _).symm) nj
  let m (v : V) := largest (net A.asLimit f j v)
  change Integrable m A.D.μ at hi
  change (∫ v, m v ∂A.D.μ) ≤ 0 at hu
  have hle : d ≤ᵐ[A.D.μ] fun v => m v + δ := by
    filter_upwards [ground_ae A hM] with v hv
    obtain ⟨y,hy,hd'⟩ := hs' v hv
    let a : s := ⟨y,hy⟩
    refine hd'.trans (add_le_add_left (le_trans ?_ (le_largest (net A.asLimit f j v) a)) _)
    have tu (k : T) := ground_unit A hv (ht.1.ne_zero k)
    have hf : (fun i => Real.log (A.asLimit.G.abs v (f a i))) =
        Sum.elim (fun i => A.log (y.val i) v) (fun _ : T => 0) := by
      funext i
      rcases i with i|k
      · exact A.log_abs v (y.val i)
      · change Real.log (A.abs v (algebraMap M E (t k))) = 0
        rw [tu,Real.log_one]
    change score hx A v y ≤ Joint.net A.asLimit f j v a
    simp only [score,Joint.net,hf,drop_coefficients]
    refine sub_le_sub ?_ le_rfl
    change A.log (relative hx y.val) v ≤ Real.log (A.abs v (j a))
    simp only [j,map_mul,map_prod,map_inv₀,tu,inv_one,Finset.prod_const_one,mul_one,A.log_abs]
    exact le_rfl
  refine le_trans (integral_mono_ae hd (hi.add (integrable_const δ)) hle) ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const δ), integral_const, smul_eq_mul]
  exact add_le_of_nonpos_left hu

end Relative


section Uniform
open Filter Marked Adelic OAI.NumberTheory.Vojta.Unbounded.Switch

variable {ι K : Type} [Field K] [CharZero K]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] {u : Ultrafilter ι}

/-- All extensions, including those on a single fixed algebraic closure
at every index. No numbering of places above a given v is required. -/
structure Above (F : ι → Type) [∀ i, Field (F i)] [∀ i, CharZero (F i)] where
  i : ι
  v : Place ℚ
  w : AbsoluteValue (F i) ℝ
  restr : ∀ q, w (algebraMap ℚ (F i) q) = v.abv q

namespace Above

private lemma triangle (z : Above F) {x y : F z.i} {c : ℝ}
    (h : z.w x ≤ Real.exp c) (g : z.w y ≤ Real.exp c) :
    z.w (x + y) ≤ Real.exp (Finsupp.single none (Real.log 2) z.v.base + c) := by
  by_cases ht : z.v.IsInf
  · rw [show z.v.base = none from ht, Finsupp.single_eq_same, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    exact (z.w.add_le ..).trans (add_le_add h g)
  rw [Finsupp.single_eq_of_ne (show z.v.base ≠ none from ht), zero_add]
  have hn : IsNonarchimedean z.w := nonarch_of_nat _ fun n => by
    rw [← map_natCast (algebraMap ℚ _),z.restr]
    exact (z.v.isNonarchimedean ht).apply_natCast_le_one (by simp) (map_one _)
  exact (hn x y).trans (max_le h g)

variable (ψ : K →+* Ultrafield u F) (l : Ultrafilter (Above F))

/-- Adapts the adèlic centre of OAI Geometry.Height.Center to absolute
values on arbitrary extensions. The ring lives directly on K. -/
private def ring : ValuationSubring K where
  carrier := {x | ∃ a, Ultrafield.mk a = ψ x ∧ ∃ C : PlaceBound,
    ∀ᶠ z : Above F in l.toFilter, z.w (a z.i) ≤ Real.exp (C z.v.base)}
  zero_mem' := ⟨0,by simp,0,Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨1,by simp,0,Eventually.of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro x ⟨a,e,C,h⟩
    exact ⟨-a,by rw [map_neg,e,map_neg],C,by simpa using h⟩
  add_mem' := by
    rintro x y ⟨a,e,C,h⟩ ⟨b,d,D,g⟩
    refine ⟨a+b,by rw [map_add,e,d,map_add],Finsupp.single none (Real.log 2) + (C ⊔ D),?_⟩
    filter_upwards [h,g] with z hz gz
    exact triangle z (hz.trans (Real.exp_le_exp.mpr (le_max_left ..)))
      (gz.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  mul_mem' := by
    rintro x y ⟨a,e,C,h⟩ ⟨b,d,D,g⟩
    refine ⟨a*b,by rw [map_mul,e,d,map_mul],C+D,?_⟩
    filter_upwards [h,g] with z hz gz
    rw [Finsupp.add_apply, Real.exp_add, Pi.mul_apply, map_mul]
    exact mul_le_mul hz gz (z.w.nonneg _) (Real.exp_pos _).le
  mem_or_inv_mem' x := by
    obtain ⟨a,e⟩ := Ultrafield.mk_surjective (ψ x)
    rcases Ultrafilter.eventually_or.mp
        (show ∀ᶠ z : Above F in l.toFilter, z.w (a z.i) ≤ 1 ∨ 1 ≤ z.w (a z.i) from
          Eventually.of_forall fun _ => le_total ..) with h | h
    · exact Or.inl ⟨a,e,0,by simpa using h⟩
    refine Or.inr ⟨a⁻¹, by rw [Ultrafield.mk_inv, e, map_inv₀],0,?_⟩
    filter_upwards [h] with z hz
    simpa using inv_le_one_of_one_le₀ hz

private lemma rat (q : ℚ) : algebraMap ℚ K q ∈ ring ψ l := by
  obtain ⟨C,hC⟩ := exists_abv_placeBound q
  refine ⟨algebraMap ℚ (∀ i, F i) q, by
    rw [ψ.map_rat_algebraMap]
    exact (Ultrafield.mk (u := u) (F := F)).map_rat_algebraMap q,C,?_⟩
  exact Eventually.of_forall fun z => (z.restr q).trans_le (hC z.v)

private lemma compare (hl : Tendsto Above.i l.toFilter u.toFilter)
    {x y : K} {a b : ∀ i, F i} (ha : Ultrafield.mk a = ψ x)
    (hb : Ultrafield.mk b = ψ y) (hy : y ≠ 0)
    (h : (ring ψ l).valuation x ≤ (ring ψ l).valuation y) :
    ∃ C : PlaceBound, ∀ᶠ z : Above F in l.toFilter,
      z.w (a z.i) ≤ Real.exp (C z.v.base) * z.w (b z.i) := by
  have hm : x / y ∈ ring ψ l :=
    ((ring ψ l).valuation_le_one_iff _).mp (by
      rw [map_div₀]
      exact (div_le_one₀ ((ring ψ l).valuation.pos_iff.mpr hy)).mpr h)
  obtain ⟨d,hd,C,hC⟩ := hm
  have he : ∀ᶠ i in u, d i * b i = a i := by
    apply Ultrafield.mk_eq_mk.mp (show Ultrafield.mk (d * b) = Ultrafield.mk a from ?_)
    rw [map_mul,hd,hb,ha,← map_mul,div_mul_cancel₀ _ hy]
  refine ⟨C, ?_⟩
  filter_upwards [hC,hl.eventually he] with z hz ez
  rw [← ez,map_mul]
  exact mul_le_mul_of_nonneg_right hz (z.w.nonneg _)

end Above

variable {M E I : Type} [Field M] [Field E] [CharZero E]
  [Algebra M E] [Algebra E K] [Algebra M K] [IsScalarTower M E K]
  [Algebra.IsAlgebraic E K] [Fintype I] [DecidableEq I]
  {x : I → E} (hx : IsTranscendenceBasis M x) {φ : E →+* Ultrafield u (Rational ι)}
  (P : Extension φ K F)

/-- Actual words, ending with the identity separated chart. -/
abbrev WordChart := {y : I → E // relative hx y ≠ 0 ∧ ∃ n, Bonus.Word M n x y}

/-- Lemma 5.1, before rescaling, for E = M(X) or any algebraic
extension of it. One finite list of words and one finitely supported logarithmic
error work simultaneously for all late indices, all v and **all**
extensions w above v. Neither bounded heights nor smallness is needed. -/
theorem uniform_domination {B : Type} [Finite B] (f : B → I → K)
    (hf : ∀ b, relative hx.algebraMap_comp (f b) ≠ 0)
    {J : B → ∀ i, F i}
    (hJ : ∀ b, Ultrafield.mk (J b) = P.ψ (relative hx.algebraMap_comp (f b))) :
    ∃ (Y : Finset (WordChart hx)) (C : PlaceBound), Y.Nonempty ∧ 0 ≤ C ∧
      ∀ᶠ i in u, ∀ (v : Place ℚ) (w : AbsoluteValue (F i) ℝ),
        (∀ q, w (algebraMap ℚ (F i) q) = v.abv q) →
        ∀ b, ∃ y ∈ Y, w (J b i) ≤
          Real.exp (C v.base) * v.abv ((φ (relative hx y.val)).rep i) := by
  classical
  let A := Finset (WordChart hx) × PlaceBound
  let good (b : B) (a : A) (z : Above F) : Prop :=
    ∃ y ∈ a.1, z.w (J b z.i) ≤
      Real.exp (a.2 z.v.base) * z.v.abv ((φ (relative hx y.val)).rep z.i)
  have mono (b : B) : Monotone (good b) := by
    rintro a a' h z ⟨y,hy,he⟩
    exact ⟨y,Finset.mem_of_subset h.1 hy,he.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (h.2 _)) (z.v.abv.nonneg _))⟩
  have one (b : B) :
      ∃ a : A, ∀ᶠ z in comap Above.i u.toFilter, good b a z := by
    apply Stage.Spot.compact_aux (f := good b) (mono b).directed_le
    intro l hl
    let O := Above.ring P.ψ l
    obtain ⟨y,hy,h⟩ := valuative hx O.valuation
      (fun q => (O.valuation_le_one_iff _).mpr (Above.rat _ _ q)) _ (hf b)
    obtain ⟨C,hC⟩ := Above.compare P.ψ l (map_le_iff_le_comap.mpr hl)
      (hJ b) (P.lift (relative hx y)) ((map_ne_zero _).mpr hy.1) h
    refine ⟨({⟨y,hy⟩},C),?_⟩
    filter_upwards [hC] with z hz
    exact ⟨⟨y,hy⟩,Finset.mem_singleton_self _,by rwa [z.restr] at hz⟩
  choose a ha using one
  obtain ⟨c,hc⟩ := (Set.finite_range a).bddAbove
  let y₀ : WordChart hx := ⟨x,(anchor hx).property,0,.refl _⟩
  let d : A := c ⊔ ({y₀},0)
  refine ⟨d.1,d.2,⟨y₀,?_⟩,?_,?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · exact le_sup_right
  filter_upwards [Filter.eventually_all.mpr (fun b => eventually_comap.mp (ha b))]
    with i hi v w hw b
  let z : Above F := ⟨i,v,w,hw⟩
  exact mono b ((hc (Set.mem_range_self b)).trans (show c ≤ d from le_sup_left))
    z (hi b z rfl)
end Uniform

end VojtaGVF.Charts
