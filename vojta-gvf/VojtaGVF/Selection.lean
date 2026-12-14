module

public import VojtaGVF.Domination
public import VojtaGVF.Window
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Charts

section RestrictedSum
open Filter Topology MeasureTheory
open scoped ENNReal Classical
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)
open Marked Adelic Distribution Joint

variable {ι E : Type} [Field E] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Ultrafield u (Adelic.Rational ι)}
  (A : System u H φ) (S : ι → Finset (Place ℚ))
local notation "Z" => Site (Adelic.Rational ι)
local notation "V" => Fibre u (Adelic.Rational ι)

def region : Set Z := {z | z.2 ∈ S z.1}

def price (s : Finset (Place ℚ)) : ℝ := ∑ w ∈ s, step w

def charge (z : Z) := (region S).indicator (fun z => step z.2) z

private lemma supported (f : Z → ℝ) (i : ι) :
    Function.HasFiniteSupport (fun w => (region S).indicator f ⟨i,w⟩) := by
  apply (S i).finite_toSet.subset
  intro w hw
  exact Classical.byContradiction fun h => hw (Set.indicator_of_notMem (show (⟨i,w⟩ : Z) ∉ region S from h) _)

private lemma restricted_sum (f : Z → ℝ) (i : ι) :
    (∑ᶠ w, weight (F := Adelic.Rational ι) ⟨i,w⟩ * (region S).indicator f ⟨i,w⟩) =
    ∑ w ∈ S i, f ⟨i,w⟩ := by
  simp only [weight,Place.rat_weight,one_mul]
  rw [finsum_eq_sum_of_support_subset _ (s := S i) (by
    intro w hw
    exact Classical.byContradiction fun h => hw (Set.indicator_of_notMem (show (⟨i,w⟩ : Z) ∉ region S from h) _))]
  exact Finset.sum_congr rfl fun w hw => Set.indicator_of_mem (show (⟨i,w⟩ : Z) ∈ region S from hw) _

lemma budget (hh : Tendsto H u atTop) (hc : ∃ C : ℝ, ∀ᶠ i in u, price (S i) ≤ C * H i) :
    Budget u H weight (charge S) := by
  obtain ⟨C,hC⟩ := hc
  refine finiteBudget (supported S _) hh ⟨C,?_⟩
  have hn (z : Z) : 0 ≤ charge S z := Set.indicator_nonneg (fun _ _ => step_nonneg _) _
  filter_upwards [hC] with i hi
  simp only [abs_of_nonneg (hn _)]
  exact (restricted_sum S (fun z => step z.2) i).trans_le hi

lemma sum_limit {d : Z → ℝ} {g : V → ℝ}
    (h : Limits (fun z => (region S).indicator d z / A.D.s z) g) :
    Integrable g A.D.μ ∧ Tendsto (fun i => (∑ w ∈ S i, d ⟨i,w⟩) / H i) u
      (𝓝 (∫ v, g v ∂A.D.μ)) := by
  obtain ⟨l,hi,hl,ht⟩ := A.D.realize (Eventually.of_forall (supported S d)) fun v => ⟨_,h v⟩
  have he : g = ⇑l := funext fun v => tendsto_nhds_unique (h v) (hl v)
  rw [he]
  exact ⟨hi,ht.congr fun i => congrArg (· / H i) (restricted_sum S d i)⟩

theorem charge_limit [Countable E] (h : Controlled u A.D.s (charge S)) :
    ∃ c : V → ℝ, Integrable c A.D.μ ∧
      Tendsto (fun i => price (S i) / H i) u (𝓝 (∫ v, c v ∂A.D.μ)) ∧
      (∀ v ∈ patch u (region S), ENNReal.ofReal (c v) = gap A.asLimit v) ∧ ∀ v, 0 ≤ c v := by
  obtain ⟨c,_,hl,_⟩ := A.D.integral _ h
  obtain ⟨hi,ht⟩ := sum_limit A S (d := fun z => step z.2) hl
  refine ⟨c,hi,ht,?_,?_⟩
  · intro v hv
    apply tendsto_nhds_unique (ENNReal.tendsto_ofReal (hl v))
    refine (gap_limit A.asLimit v).congr' ?_
    filter_upwards [show ∀ᶠ z in v.val, z ∈ region S from hv] with z hz
    rw [charge,Set.indicator_of_mem hz]
    rfl
  · intro v
    refine ge_of_tendsto (hl v) (Eventually.of_forall fun z =>
      div_nonneg ?_ (A.D.pos _).le)
    exact Set.indicator_nonneg (fun _ _ => step_nonneg _) _

variable {K B : Type} [Field K] [Algebra E K] [Algebra.IsAlgebraic E K]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  (P : Extension φ K F) [Fintype B] [Nonempty B]

/-- The maximizing chart may depend on both the index and the place. -/
def localMax (J : B → ∀ i, F i) (z : Z) :=
  largest (fun a => Real.log (P.w z (J a z.1)))

def onFibre (j : B → K) : V → ℝ :=
  (patch u (region S)).indicator fun v => largest fun a => Real.log (P.abs A v (j a))

theorem max_limit {j : B → K} {J : B → ∀ i, F i} (hJ : ∀ a, Ultrafield.mk (J a) = P.ψ (j a)) :
    Integrable (onFibre A S P j) A.D.μ ∧
      Tendsto (fun i => (∑ w ∈ S i, localMax P J ⟨i,w⟩) / H i) u
        (𝓝 (∫ v, onFibre A S P j v ∂A.D.μ)) := by
  have h : Limits (fun z => localMax P J z / A.D.s z)
      (fun v : V => largest fun a => Real.log (P.abs A v (j a))) := by
    intro v
    refine (largest_lim (fun a => P.limit A v (hJ a))).congr ?_
    exact fun z => (largest_div _ (A.D.pos z).le).symm
  apply sum_limit
  intro v
  refine (h.indicator (region S) v).congr fun z => ?_
  by_cases hz : z ∈ region S
  · simp only [Set.indicator_of_mem hz]
  · simp only [Set.indicator_of_notMem hz,zero_div]

theorem outside {I : Type} {x : I → E} {X : I → ι → ℚ}
    (hX : ∀ j, Ultrafield.mk (X j) = φ (x j))
    (ho : ∀ᶠ i in u, ∀ w : Place ℚ, w ∉ S i → ∀ j, w.abv (X j i) ≤ 1)
    {v : V} (hv : v ∉ patch u (region S)) : ∀ j, A.log (x j) v ≤ 0 := by
  intro j
  apply le_of_tendsto (A.log_limit v (hX j))
  have hout : ∀ᶠ z in v.val, z ∉ region S := Ultrafilter.compl_mem_iff_notMem.mpr hv
  filter_upwards [hout,v.tendsto_fst.eventually ho] with z hz hi
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (z.2.abv.nonneg _) (hi _ hz j)) (A.D.pos z).le

end RestrictedSum

section Selection
open Filter Topology MeasureTheory
open scoped ENNReal Classical
open Marked Adelic Distribution Joint

variable {ι M E K I B : Type} [Field M] [Field E] [Field K]
  [CharZero M] [CharZero E] [CharZero K]
  [Algebra.EssFiniteType ℚ M] [Algebra.EssFiniteType ℚ E]
  [Algebra M E] [Algebra E K] [Algebra M K] [IsScalarTower M E K] [Algebra.IsAlgebraic E K]
  [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (Adelic.Rational ι)}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  (hh : Tendsto H u atTop)
  (hb : ∀ a, ∃ C, ∀ᶠ i in u, height ((φ a).rep i) ≤ C * H i)
  (hM : ∀ a : M, φ (algebraMap M E a) ∈ Sequences.k hh)
  (P : Extension φ K F) [Fintype B] [Nonempty B]
  (f : B → I → K) (hf : ∀ b, relative hx.algebraMap_comp (f b) ≠ 0)
  {X : I → ι → ℚ} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j))
  {J : B → ∀ i, F i}
  (hJ : ∀ b, Ultrafield.mk (J b) = P.ψ (relative hx.algebraMap_comp (f b)))

include hx hh hb hM hf hX hJ in
/-- Equation (4.1), including algebraic charts and arbitrary choices of
the extended absolute values. Only the input coordinates must be rational.
Both normalized sums actually converge along the given ultrafilter. -/
theorem jacobian_limit (S : ι → Finset (Place ℚ))
    (ho : ∀ᶠ i in u, ∀ w : Place ℚ, w ∉ S i → ∀ j, w.abv (X j i) ≤ 1)
    (hc : ∃ C : ℝ, ∀ᶠ i in u, price (S i) ≤ C * H i) :
    ∃ a b : ℝ,
      Tendsto (fun i => (∑ w ∈ S i, localMax P J ⟨i,w⟩) / H i) u (𝓝 a) ∧
      Tendsto (fun i => price (S i) / H i) u (𝓝 b) ∧ a ≤ b := by
  have := countableField E
  obtain ⟨A,hA⟩ := Adelic.construct hh φ hb (fun _ : Unit => charge S) (fun _ => budget S hh hc)
  obtain ⟨c,ic,tc,hc',hc₀⟩ := charge_limit A S (hA ())
  obtain ⟨ig,tg⟩ := max_limit A S P hJ
  refine ⟨_,_,tg,tc,?_⟩
  rw [← sub_nonpos, ← integral_sub ig ic]
  refine relative_bound hx A hb hM (ig.sub ic) fun δ hδ => ?_
  obtain ⟨s,hs,h⟩ := finite_domination hx A P f hf hδ
  refine ⟨s,hs,fun v hv => ?_⟩
  unfold onFibre
  by_cases hr : v ∈ patch u (region S)
  · rw [Set.indicator_of_mem hr]
    obtain ⟨b,hb'⟩ := largest_eq
      (fun b => Real.log (P.abs A v (relative hx.algebraMap_comp (f b))))
    obtain ⟨y,hy,he⟩ := h v hv b
    refine ⟨y,hy,?_⟩
    rw [hb',score,← hc' v hr,cutoff_ofReal (amplitude_nonneg _) (hc₀ v)]
    linarith only [he,min_le_right (amplitude fun i => A.log (y.val i) v) (c v)]
  · rw [Set.indicator_of_notMem hr]
    exact ⟨anchor hx,hs,(sub_nonpos.mpr (hc₀ v)).trans
      (add_nonneg (anchor_nonneg hx A (outside A S hX ho hr)) hδ.le)⟩

include hx hh hb hM hf hX hJ in
/-- The eventual inequality holds simultaneously for *all* finite sets
containing the poles. If it were to fail, the offending sets would
automatically satisfy the growth hypothesis of jacobian_limit. -/
theorem selection {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ s : Finset (Place ℚ),
      (∀ w : Place ℚ, w ∉ s → ∀ j, w.abv (X j i) ≤ 1) →
      (∑ w ∈ s, localMax P J ⟨i,w⟩) ≤ price s + ε * H i := by
  by_contra bad
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  have := countableField E
  obtain ⟨S,hS,hs⟩ := eventually_iff_exists_mem.mp bad
  choose s ho he using fun i : S => hs i i.property
  let T (i) : Finset (Place ℚ) := if h : i ∈ S then s ⟨i,h⟩ else ∅
  have ht : ∀ᶠ i in u, (∀ w : Place ℚ, w ∉ T i → ∀ j, w.abv (X j i) ≤ 1) ∧
      price (T i) + ε * H i < ∑ w ∈ T i, localMax P J ⟨i,w⟩ := by
    filter_upwards [hS] with i hi
    simp only [T,dite_eq_left hi]
    exact ⟨ho _,he _⟩
  obtain ⟨A⟩ := Adelic.ordinary hh φ hb
  obtain ⟨_,hℓ⟩ := max_limit A T P hJ
  have hp := hh.eventually (eventually_gt_atTop 0)
  have hc : ∃ C : ℝ, ∀ᶠ i in u, price (T i) ≤ C * H i := by
    refine ⟨(∫ v, onFibre A T P (fun b => relative hx.algebraMap_comp (f b)) v ∂A.D.μ)+1,?_⟩
    filter_upwards [ht,hℓ.eventually_lt_const (lt_add_one _),hp] with i hi hi' hpos
    exact (le_add_of_nonneg_right (mul_pos hε hpos).le).trans
      (hi.2.le.trans ((div_lt_iff₀ hpos).mp hi').le)
  obtain ⟨a,b,ha,hb',hab⟩ := jacobian_limit hx hh hb hM P f hf hX hJ T
    (ht.mono fun _ h => h.1) hc
  have hlt := (ha.sub hb').eventually_lt_const ((sub_nonpos.mpr hab).trans_lt hε)
  obtain ⟨i,hi,hi',hpos⟩ := (ht.and (hlt.and hp)).exists
  rw [← sub_div,div_lt_iff₀ hpos] at hi'
  linarith only [hi.2,hi']

end Selection

section FiniteCoefficients
open Filter Topology Module IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open Adelic

variable {M E K I B : Type} [Field M] [Field E] [Field K] [CharZero M] [CharZero E] [CharZero K]
  [Algebra M E] [Algebra E K] [Algebra M K] [IsScalarTower M E K] [Algebra.IsAlgebraic E K]
  {x : I → E} (hx : IsTranscendenceBasis M x)

omit [CharZero K] in
/-- Preserve finitely many algebraic dependences by descending their
witness polynomials to one finitely generated field. -/
theorem finite_relations [Fintype B] (keep : Finset M) (y : B → I → K)
    (h : ∀ b, ¬ AlgebraicIndependent M (y b)) :
    ∃ R : IntermediateField ℚ M, Algebra.EssFiniteType ℚ R ∧ (∀ a ∈ keep, a ∈ R) ∧
      ∀ b, ¬ AlgebraicIndependent R (y b) := by
  classical
  simp only [algebraicIndependent_iff,not_forall] at h
  choose p hp hn using h
  let s := keep ∪ Finset.univ.biUnion fun b => (p b).coeffs
  let R := adjoin ℚ (s : Set M)
  refine ⟨R,essFiniteType_iff.mpr (fg_adjoin_of_finite s.finite_toSet),
    fun a ha => subset_adjoin _ _ (Finset.mem_union_left _ ha), fun b hy => ?_⟩
  obtain ⟨q,hq⟩ : p b ∈ Set.range (MvPolynomial.map (algebraMap R M) (σ := I)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact ⟨⟨a,subset_adjoin _ _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,ha⟩))⟩,rfl⟩
  have h0 : q = 0 := algebraicIndependent_iff.mp hy _ (by
    rw [← MvPolynomial.aeval_map_algebraMap M,hq,hp])
  exact hn b (by rw [← hq,h0,map_zero])

include hx in
omit [CharZero K] [CharZero E] in
/-- Finite descent retains algebraicity of all chart coordinates over
the field generated by x. This permits an arbitrarily large small field. -/
theorem finite_coefficients [Fintype B] (keep : Finset M) (y : B → K) :
    ∃ R : IntermediateField ℚ M, Algebra.EssFiniteType ℚ R ∧ (∀ a ∈ keep, a ∈ R) ∧
      ∀ b, IsAlgebraic (adjoin R (Set.range x)) (y b) := by
  let z (b) := Sum.elim (fun _ : Unit => y b) (algebraMap E K ∘ x)
  have hn (b) : ¬ AlgebraicIndependent M (z b) := by
    have := (hx.algebraMap_comp (A := K)).isAlgebraic
    intro h
    exact ((AlgebraicIndependent.sumElim_iff.mp h).2.transcendental ())
      (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨R,hR,hk,hd⟩ := finite_relations keep z hn
  refine ⟨R,hR,hk,fun b => ?_⟩
  let L := adjoin R (Set.range x)
  let t (i : I) : L := ⟨x i,subset_adjoin _ _ (Set.mem_range_self _)⟩
  have ht : AlgebraicIndependent R t := AlgebraicIndependent.of_comp L.val
    (hx.1.restrictScalars (algebraMap R M).injective)
  by_contra hb
  have ha : AlgebraicIndependent L (fun _ : Unit => y b) :=
    algebraicIndependent_unique_type_iff.mpr hb
  exact hd b (ht.sumElim_comp ha)

end FiniteCoefficients

section AlgebraicCharts
open Filter Topology MeasureTheory
open scoped ENNReal Classical
open Marked Adelic Distribution Joint IntermediateField

variable {ι M E K I B : Type} [Field M] [Field E] [Field K]
  [CharZero M] [CharZero K]
  [Algebra M E] [Algebra E K] [Algebra M K] [IsScalarTower M E K] [Algebra.IsAlgebraic E K]
  [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (Adelic.Rational ι)}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  (hh : Tendsto H u atTop)
  (hM : ∀ a : M, φ (algebraMap M E a) ∈ Sequences.k hh)
  (P : Extension φ K F) [Fintype B] [Nonempty B]
  (f : B → I → K) (hf : ∀ b, relative hx.algebraMap_comp (f b) ≠ 0)
  {X : I → ι → ℚ} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j))
  {J : B → ∀ i, F i}
  (hJ : ∀ b, Ultrafield.mk (J b) = P.ψ (relative hx.algebraMap_comp (f b)))

/-- The asymptotic and uniform forms of the estimate, with s(S) computed
by one log p for each finite rational place in the given finite set. -/
structure SelectionBound (u : Ultrafilter ι) (H : ι → ℝ) (X : I → ι → ℚ)
    (ℓ : Site (Adelic.Rational ι) → ℝ) : Prop where
  limits : ∀ S : ι → Finset (Place ℚ),
    (∀ᶠ i in u, ∀ w : Place ℚ, w ∉ S i → ∀ j, w.abv (X j i) ≤ 1) →
    (∃ C : ℝ, ∀ᶠ i in u, price (S i) ≤ C * H i) →
    ∃ a b : ℝ, Tendsto (fun i => (∑ w ∈ S i, ℓ ⟨i,w⟩) / H i) u (𝓝 a) ∧
      Tendsto (fun i => price (S i) / H i) u (𝓝 b) ∧ a ≤ b
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∀ s : Finset (Place ℚ),
    (∀ w : Place ℚ, w ∉ s → ∀ j, w.abv (X j i) ≤ 1) →
    (∑ w ∈ s, ℓ ⟨i,w⟩) ≤ price s + ε * H i

set_option maxHeartbeats 800000 in
include hx hh hM hf hX hJ in
/-- The relative Jacobian estimate with no finiteness or countability
assumption on the coefficient field. In particular M can be k itself. -/
theorem jacobian (hb : ∀ j, ∃ C, ∀ᶠ i in u, height (X j i) ≤ C * H i) :
    SelectionBound u H X (localMax P J) := by
  obtain ⟨R,hR,_,hr⟩ := finite_coefficients hx ∅ (fun bi : B × I => f bi.1 bi.2)
  let L := adjoin R (Set.range x)
  let W := adjoin L (Set.range (fun bi : B × I => f bi.1 bi.2))
  have : Algebra.EssFiniteType R L :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _))
  have := Algebra.EssFiniteType.comp ℚ R L
  have : Algebra.IsAlgebraic L W := by
    apply isAlgebraic_adjoin
    rintro _ ⟨bi,rfl⟩
    exact (hr bi).isIntegral
  have : IsScalarTower R W K := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R L W,← IsScalarTower.algebraMap_apply L W K,
      ← IsScalarTower.algebraMap_apply R L K]
  let x' (i : I) : L := ⟨x i,subset_adjoin _ _ (Set.mem_range_self _)⟩
  let f' (b : B) (i : I) : W :=
    ⟨f b i,subset_adjoin _ _ (Set.mem_range_self (b,i))⟩
  have hx' : IsTranscendenceBasis R x' :=
    basis_of_adjoin (hx.1.restrictScalars (algebraMap R M).injective)
  have : FaithfulSMul L W := (faithfulSMul_iff_algebraMap_injective L W).mpr
    (algebraMap L W).injective
  have hxW : IsTranscendenceBasis R (algebraMap L W ∘ x') := hx'.algebraMap_comp
  have hxK : IsTranscendenceBasis M (algebraMap W K ∘ algebraMap L W ∘ x') :=
    hx.algebraMap_comp
  have hj (b) : algebraMap W K (relative hxW (f' b)) =
      relative hx.algebraMap_comp (f b) :=
    (relative_square hxW hxK (f' b)).symm
  have hf' (b) : relative hxW (f' b) ≠ 0 := (map_ne_zero (algebraMap W K)).mp
    ((hj b).trans_ne (hf b))
  let φ' := φ.comp L.val.toRingHom
  let P' : Extension φ' W F :=
    { ψ := P.ψ.comp (algebraMap W K)
      lift := fun a => P.lift a.val
      w := P.w
      extends_abv := P.extends_abv }
  have hJ' (b) : Ultrafield.mk (J b) = P'.ψ (relative hxW (f' b)) := by
    change _ = P.ψ (algebraMap W K _)
    rw [hj,hJ]
  have hb' : L.toSubfield ≤ (Ultrafield.bddHeight hh).comap φ := by
    refine adjoin_le_subfield _ _ ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact Sequences.small_le hh (hM a.val)
    · rintro _ ⟨i,rfl⟩
      change φ (x i) ∈ Ultrafield.bddHeight hh
      rw [← hX]
      exact Ultrafield.mk_mem_bddHeight.mpr (hb i)
  have hφ' : ∀ a, ∃ C, ∀ᶠ i in u, height ((φ' a).rep i) ≤ C * H i :=
    fun a => Ultrafield.mem_bddHeight.mp (hb' a.property)
  have hR' (a : R) : φ' (algebraMap R L a) ∈ Sequences.k hh := hM a.val
  have hX' (j) : Ultrafield.mk (X j) = φ' (x' j) := hX j
  exact ⟨jacobian_limit hx' hh hφ' hR' P' f' hf' hX' hJ',
    fun _ hε => selection hx' hh hφ' hR' P' f' hf' hX' hJ' hε⟩

end AlgebraicCharts

end VojtaGVF.Charts
