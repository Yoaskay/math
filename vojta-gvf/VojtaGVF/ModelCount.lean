module

public import VojtaGVF.Realization
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
public import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Geometry.Height.Metric

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open scoped ENNReal

namespace VojtaGVF.Model
open Distribution Adelic Joint

/-- Using extended reals avoids any implicit boundedness premise for limsup. -/
theorem limsup_nonpos {ι : Type} {p : Filter ι} {a : ι → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in p, a i ≤ δ) : limsup (fun i => (a i : EReal)) p ≤ 0 := by
  by_contra! bad
  obtain ⟨δ,hδ,hi⟩ := EReal.lt_iff_exists_real_btwn.mp bad
  apply hi.not_ge
  refine limsup_le_of_le (h := ?_)
  exact (h δ (EReal.coe_pos.mp hδ)).mono fun _ h' => EReal.coe_le_coe_iff.mpr h'

/-- Bounded changes of the height or the integral model disappear at scale H. -/
lemma normalize_error {ι : Type} {u : Filter ι} {g f H : ι → ℝ} {C a : ℝ} (hh : Tendsto H u atTop)
    (hf : Tendsto (fun i => f i / H i) u (𝓝 a)) (h : ∀ᶠ i in u, |g i - f i| ≤ C) :
    Tendsto (fun i => g i / H i) u (𝓝 a) := by
  have ht := (tendsto_const_nhds (x := C)).div_atTop hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hf.sub ht : Tendsto (fun i => f i / H i - C / H i) u (𝓝 a))
    (by simpa only [add_zero] using hf.add ht : Tendsto (fun i => f i / H i + C / H i) u (𝓝 a))
  · filter_upwards [h, hh.eventually (eventually_ge_atTop 0)] with i hi hk
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hi).1]) hk
  · filter_upwards [h, hh.eventually (eventually_ge_atTop 0)] with i hi hk
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hi).2]) hk

section Fade
variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}

variable (A : System u H φ) (v : Fibre u F)

/-- At a fixed base place the logarithm of 2 or of p gives a nonzero
constant, so division by s kills every bounded error there. -/
theorem fixed {b : Option Nat.Primes}
    (h : ∀ᶠ z : Site F in v.val, z.2.base = b) (r : ℝ) :
    Tendsto (fun z => r / A.D.s z) v.val (𝓝 0) := by
  have he : ∃ n : ℕ, ∃ d : ℝ, d ≠ 0 ∧ ∀ᶠ z : Site F in v.val, evalLog n z = d := by
    cases b with
    | none =>
      refine ⟨2,Real.log 2,(Real.log_pos (by norm_num)).ne',?_⟩
      filter_upwards [h] with z hz
      unfold evalLog
      rw [Pi.natCast_apply]
      cases e : z.2 with
      | fin w => simp [e] at hz
      | inf w => rw [Places.abv_two]
    | some p =>
      have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
      refine ⟨p.val,-Real.log p.val,neg_ne_zero.mpr (Real.log_pos hp).ne',?_⟩
      filter_upwards [h] with z hz
      unfold evalLog
      rw [Pi.natCast_apply]
      cases e : z.2 with
      | fin w =>
        have hw : w.resPrime = p := Option.some.inj (e ▸ hz : (Place.fin w).base = some p)
        rw [Place.abv_fin,← hw,w.abv_resPrime,Real.log_inv]
      | inf w => simp [e] at hz
  obtain ⟨n,d,hd,hn⟩ := he
  have ht := (A.nat_limit v n).const_mul (r/d)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn] with z hz
  rw [hz,← mul_div_assoc,div_mul_cancel₀ _ hd]

theorem fade (P : PlaceBound) :
    Tendsto (fun z : Site F => P z.2.base / A.D.s z) v.val (𝓝 0) := by
  rcases move_or_fix v.val (fun z : Site F => z.2.base) with h|⟨b,hb⟩
  · have ht : ∀ᶠ p in cofinite, P p = 0 := eventually_cofinite.mpr P.hasFiniteSupport
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually ht] with z hz
    rw [hz,zero_div]
  · exact (fixed A v hb (P b)).congr' (hb.mono fun _ he => by dsimp only; rw [he])

/-- Transfer through a two-sided adelic error bound. -/
theorem near {f g : Site F → ℝ} {a : ℝ} (hg : Tendsto (fun z => g z / A.D.s z) v.val (𝓝 a))
    (P : PlaceBound) (h : ∀ᶠ z in v.val, |f z - g z| ≤ P z.2.base) :
    Tendsto (fun z => f z / A.D.s z) v.val (𝓝 a) := by
  have ht := hg.sub (fade A v P)
  have hs := hg.add (fade A v P)
  rw [sub_zero] at ht
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hs ?_ ?_
  · filter_upwards [h] with z hz
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hz).1]) (A.D.pos z).le
  · filter_upwards [h] with z hz
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hz).2]) (A.D.pos z).le

end Fade

section Metric
variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} [IsProper π] {B : X.Line} {D : Set X}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {x : ∀ i, X.pt (F i)}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))

/-- Rational functions are controlled by the chosen scale. -/
def Growth (u : Ultrafilter ι) (H : ι → ℝ) (x : ∀ i, X.pt (F i)) :=
  ∀ a : X.Fn, ∃ C : ℝ, ∀ᶠ i in u, height (eval x a i) ≤ C * H i

include hx in
/-- The scale may dominate any big Weil height. -/
theorem growth_of_big (π : X ⟶ Sp K) [IsProper π] {L : X.Line} (b : Big L)
    {g : X → ℝ} (wg : IsWeil L g) (hh : Tendsto H u atTop)
    (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i) : Growth u H x := by
  obtain ⟨c,hc⟩ := hg
  intro a
  obtain ⟨Z,hZ,nZ,n,_,C,est⟩ := heightSpec.eval_big π wg b (genRepr_reg a)
  refine ⟨n * c + 1,?_⟩
  filter_upwards [hc,hh.eventually (eventually_ge_atTop C),
    hx.eventually (hZ.isOpen_compl.mem_nhds (generic_avoid hZ nZ))] with i hi hC hz
  exact (est _ hz).trans (by
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) hC)

omit [∀ i, NumberField (F i)] in
/-- The generic family realizes the function field in the field of germs. -/
def genericMap : X.Fn →+* Ultrafield u F where
  toFun a := Ultrafield.mk (eval x a)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr (eval_one hx)).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr (eval_zero hx)
  map_add' a b :=
    (Ultrafield.mk_eq_mk (y := eval x a + eval x b) |>.mpr (eval_add hx a b)).trans (map_add ..)
  map_mul' a b :=
    (Ultrafield.mk_eq_mk (y := eval x a * eval x b) |>.mpr (eval_mul hx a b)).trans (map_mul ..)

variable (A : System u H (genericMap hx))

def localHeight (m : HeightMetric B) (s : X.Raw) (x : ∀ i, X.pt (F i)) (z : Site F) : ℝ :=
  m.price (x z.1) z.2 - Real.log (z.2.abv ((x z.1).eval s))

def Center (x : ∀ i, X.pt (F i)) (v : Fibre u F) (c : X) :=
  IsCenter (F := fun z : Site F => F z.1) v.val (fun z => x z.1) (fun z => z.2) c

omit [IsIntegral X] in
lemma center (π : X ⟶ Sp K) [IsProper π] (x : ∀ i, X.pt (F i)) (v : Fibre u F) :
    ∃ c, Center x v c := heightSpec.exists_center π v.val _ _

/-- At the centre c, the rational section s is compared with a regular
frame t. No continuity of the choice of t with respect to v is assumed. -/
theorem frame_limit (m : HeightMetric B) {s : X.Raw}
    (hs : B.RegAt (genericPoint X) s) (hu : IsUnit (s (genericPoint X)))
    (v : Fibre u F) {c : X} (hc : Center x v c) {t : X.Rawˣ} (ht : B.RegAt c t.val) :
    Tendsto (fun z => localHeight m s x z / A.D.s z) v.val
      (𝓝 (-A.log (X.atGen (s * t⁻¹.val)) v)) := by
  have hg := (ht.eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  have hr : (1 : X.Line).RegAt (genericPoint X) (s * t⁻¹.val) := by
    simpa only [mul_inv_cancel] using hs.mul hg.inv
  let a := X.atGen (s * t⁻¹.val)
  obtain ⟨P,hP⟩ := m.frame hc ht (Pi.isUnit_iff.mp t.isUnit _)
  have ha : Tendsto (fun z : Site F => -evalLog (eval x a) z / A.D.s z)
      v.val (𝓝 (-A.log a v)) :=
    (A.log_limit v (x := a) (X := eval x a) rfl).neg.congr fun z => (neg_div ..).symm
  refine near A v ha P ?_
  filter_upwards [hP,v.tendsto_fst.eventually (eval_eq hx hr.scheme (f := a) rfl),
    v.tendsto_fst.eventually (hx.eventually (hs.eventually_isUnit hu))] with z h he hu'
  have hn : (x z.1).eval s ≠ 0 := (hu'.map (x z.1).evalOs).ne_zero
  have ht' := (t.isUnit.map (x z.1).eval).ne_zero
  have ei : (x z.1).eval t⁻¹.val = ((x z.1).eval t.val)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one])
  rw [localHeight,evalLog,he,map_mul,ei,← div_eq_mul_inv,map_div₀,
    Real.log_div (z.2.abv.pos hn).ne' (z.2.abv.pos ht').ne']
  rw [show ∀ p a b : ℝ, p - a - -(a-b) = p - b by intros; ring]
  exact h

omit [IsIntegral X] in
lemma finite_price (m : HeightMetric B) (s : X.Raw) (x : ∀ i, X.pt (F i)) (i : ι) :
    Function.HasFiniteSupport (fun w => localHeight m s x ⟨i,w⟩) :=
  (heightSpec.finite_price m (x i)).sub (Place.hasFiniteSupport_log ((x i).eval s))

omit [IsIntegral X] in
lemma sum_price (m : HeightMetric B) (s : X.Raw) (x : ∀ i, X.pt (F i)) (i : ι) :
    (∑ᶠ w : Place (F i), weight (F := F) ⟨i,w⟩ * localHeight m s x ⟨i,w⟩) = m.height (x i) := by
  have hp : Function.HasFiniteSupport (fun w : Place (F i) => w.weight * m.price (x i) w) :=
    (heightSpec.finite_price m _).mul_right _
  have hl : Function.HasFiniteSupport (fun w : Place (F i) => w.weight *
      Real.log (w.abv ((x i).eval s))) := (Place.hasFiniteSupport_log _).mul_right _
  simp only [localHeight,weight,mul_sub,finsum_sub_distrib hp hl,Place.product_formula,sub_zero]
  rfl

/-- The normalized limit and its integral are obtained for every line
bundle with a rational frame, on the same space for all of them. -/
theorem metric_limit (π : X ⟶ Sp K) [IsProper π] (m : HeightMetric B) {s : X.Raw}
    (hs : B.RegAt (genericPoint X) s) (hu : IsUnit (s (genericPoint X))) :
    ∃ g : C(Fibre u F,ℝ), Integrable g A.D.μ ∧
      Limits (fun z => localHeight m s x z / A.D.s z) g ∧
      Tendsto (fun i => m.height (x i) / H i) u (𝓝 (∫ v, g v ∂A.D.μ)) := by
  have h (v : Fibre u F) : ∃ a,
      Tendsto (fun z => localHeight m s x z / A.D.s z) v.val (𝓝 a) := by
    obtain ⟨c,hc⟩ := center π x v
    obtain ⟨t,ht⟩ := B.exists_frame' c
    exact ⟨_,frame_limit hx A m hs hu v hc ht⟩
  obtain ⟨g,hi,hg,ht⟩ := A.D.realize (Eventually.of_forall (finite_price m s x)) h
  exact ⟨g,hi,hg,ht.congr fun i => by rw [sum_price]⟩

theorem weil_limit (π : X ⟶ Sp K) [IsProper π] {f : X → ℝ} (hf : IsWeil B f)
    {s : X.Raw} (hs : B.RegAt (genericPoint X) s) (hu : IsUnit (s (genericPoint X))) :
    ∃ m : HeightMetric B, ∃ g : C(Fibre u F,ℝ), Integrable g A.D.μ ∧
      Limits (fun z => localHeight m s x z / A.D.s z) g ∧
      Tendsto (fun i => f (x i).support / H i) u (𝓝 (∫ v, g v ∂A.D.μ)) := by
  obtain ⟨m,C,hC⟩ := hf
  obtain ⟨g,hi,hg,ht⟩ := metric_limit hx A π m hs hu
  have h₀ := ht.sub (A.growth.const_div_atTop C)
  have h₁ := ht.add (A.growth.const_div_atTop C)
  rw [sub_zero] at h₀
  rw [add_zero] at h₁
  refine ⟨m,g,hi,hg,tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁ ?_ ?_⟩
  · filter_upwards [A.growth.eventually (eventually_ge_atTop 0)] with i hi
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hC (x i))).1]) hi
  · filter_upwards [A.growth.eventually (eventually_ge_atTop 0)] with i hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hC (x i))).2]) hi

end Metric

section ModelCount
variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} [IsProper π] {B : X.Line} {D : Set X}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {x : ∀ i, X.pt (F i)}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))

variable (A : System u H (genericMap hx))

def contact (M : ReductionModel π) (D : Set X) (x : ∀ i, X.pt (F i)) (z : Site F) : ℝ :=
  M.localCount D (x z.1) z.2

omit [IsIntegral X] [IsProper π] in
lemma contact_le (M : ReductionModel π) (D : Set X) (x : ∀ i, X.pt (F i)) (z : Site F) :
    contact M D x z ≤ step z.2 := by
  unfold contact
  cases z.2 with
  | inf _ => exact le_rfl
  | fin w =>
    rw [ReductionModel.localCount]
    split
    · exact (step_eq_log w).ge
    · exact step_nonneg _

omit [IsIntegral X] in
lemma units_at_center {z : X} {w : ∀ i, Place (F i)} (hc : IsCenter u x w z) (hm : Tendsto (fun i => (w i).base) u cofinite)
    {s : X.Raw} (hs : X.RegAt z s) :
    ∀ᶠ i in u, (w i).abv ((x i).eval s) ≤ 1 ∧
      ((w i).abv ((x i).eval s) < 1 ↔ ¬IsUnit (s z)) := by
  refine Eventually.and ?_ ?_
  · obtain ⟨P,hP⟩ := hc.upper hs
    filter_upwards [hm.eventually P.hasFiniteSupport,hP] with i hi h
    rwa [show P (w i).base = 0 from hi,Real.exp_zero] at h
  by_cases hu : IsUnit (s z)
  · obtain ⟨P,hP⟩ := (hc.unit_iff hs).mp hu
    filter_upwards [hm.eventually P.hasFiniteSupport,hP] with i hi h
    rw [show P (w i).base = 0 from hi,neg_zero,Real.exp_zero] at h
    exact iff_of_false (not_lt_of_ge h) (not_not.mpr hu)
  have hl : ¬∀ᶠ i in u, 1 ≤ (w i).abv ((x i).eval s) :=
    fun h => hu ((hc.unit_iff hs).mpr ⟨0,by simpa using h⟩)
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hl)] with i hi
  exact iff_of_true (lt_of_not_ge hi) hu

omit [IsIntegral X] in
/-- Moving primes. The contact test is strictly less than one precisely
for the functions in the maximal ideal of the centre. -/
lemma moving {v : Fibre u F} {c : X} (hc : Center x v c)
    (hm : Tendsto (fun z : Site F => z.2.base) v.val cofinite) {s : X.Raw}
    (hs : X.RegAt c s) :
    ∀ᶠ z : Site F in v.val, z.2.abv ((x z.1).eval s) < 1 ↔ ¬IsUnit (s c) := by
  exact (units_at_center (F := fun z : Site F => F z.1) (x := fun z => x z.1)
    (w := fun z => z.2) hc hm hs).mono fun _ hi => hi.2

variable [Countable X.Fn]

omit [IsProper π] in
/-- A local equation of D computes the actual contact indicator in the
limit. For a fixed base place both the step and the normalized count vanish. -/
theorem equation (M : ReductionModel π) (hD : IsClosed D) (v : Fibre u F) {c : X}
    (hc : Center x v c) {s : X.Raw} (hs : X.RegAt c s)
    (hs' : IsUnit (s c) ↔ c ∉ D) (hn : IsUnit (s (genericPoint X))) :
    Tendsto (fun z => contact M D x z / A.D.s z) v.val
      (𝓝 (cutoff (-A.log (X.atGen s) v) (gap A.asLimit v))) := by
  classical
  have hg := (hs.eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  rcases move_or_fix v.val (fun z : Site F => z.2.base) with hm|⟨b,hb⟩
  · let a := X.atGen s
    have htest := ((Test.log A.asLimit (x := a) (X := eval x a) rfl).neg.truncated).lim v
    change Tendsto _ (v.val : Filter (Site F)) (𝓝 (cutoff (-Real.log (A.abs v a)) (gap A.asLimit v))) at htest
    rw [A.log_abs] at htest
    refine htest.congr' ?_
    filter_upwards [moving hc hm hs,countSpec.center M hD hc hm,
      v.tendsto_fst.eventually (eval_eq hx hg (f := a) rfl),
      v.tendsto_fst.eventually (hx.eventually (hg.eventually_isUnit hn))] with z hz hm' he hu
    have hn' : (x z.1).eval s ≠ 0 := (hu.map (x z.1).evalOs).ne_zero
    have hp := z.2.abv.pos hn'
    apply congrArg (· / A.D.s z)
    simp only [once,he,neg_pos,Real.log_neg_iff hp,hz,hs',not_not]
    unfold contact
    cases e : z.2 with
    | inf _ => split <;> rfl
    | fin w =>
      rw [ReductionModel.localCount]
      exact if_congr (hm' w e).symm (step_eq_log w) rfl
  · have ht : Tendsto (fun z => step z.2 / A.D.s z) v.val (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (fixed A v hb (maxCharge b))
      · exact .of_forall fun _ => div_nonneg (step_nonneg _) (A.D.pos _).le
      · exact hb.mono fun z hz => div_le_div_of_nonneg_right
          ((step_le z.2).trans_eq (congrArg maxCharge hz)) (A.D.pos z).le
    have h0 : gap A.asLimit v = 0 :=
      (tendsto_nhds_unique (gap_limit A.asLimit v) (ENNReal.tendsto_ofReal ht)).trans
        ENNReal.ofReal_zero
    simp only [h0,cutoff, min_eq_right (show (0:ℝ≥0∞) ≤ _ from bot_le),ENNReal.toReal_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun z => div_nonneg (M.localCount_nonneg _ _ _) (A.D.pos z).le)
      (.of_forall fun z => div_le_div_of_nonneg_right (contact_le M D x z) (A.D.pos z).le)

def truncated (l : Fibre u F → ℝ) (v : Fibre u F) := cutoff (l v) (gap A.asLimit v)

/-- λ is computed from O(D), its canonical section and the actual centre
at each place. Contact is defined by the proper model M used in Theorem A. -/
structure BoundaryFormula (M : ReductionModel π) (D : Set X)
    (l : C(Fibre u F,ℝ)) : Prop where
  metric : ∃ m : HeightMetric (boundaryLine D),
    Limits (fun z => localHeight m (boundarySection D) x z / A.D.s z) l
  nonneg : ∀ v, 0 ≤ l v
  local_limit : Limits (fun z => contact M D x z / A.D.s z) (truncated hx A l)
  continuous : Continuous (truncated hx A l)
  integrable : Integrable (truncated hx A l) A.D.μ
  total : Tendsto (fun i => M.count D (x i) / H i) u
    (𝓝 (∫ v, truncated hx A l v ∂A.D.μ))

omit [Countable X.Fn] in
lemma effective (π : X ⟶ Sp K) [IsProper π] {s : X.Raw} (hs : B.Reg s)
    (h0 : IsUnit (s (genericPoint X))) (m : HeightMetric B) {l : Fibre u F → ℝ}
    (hl : Limits (fun z => localHeight m s x z / A.D.s z) l)
    (v : Fibre u F) : 0 ≤ l v := by
  obtain ⟨c,hc⟩ := center π x v
  obtain ⟨P,hP⟩ := m.upper hc (hs c)
  have ht := (fade A v P).neg
  rw [neg_zero] at ht
  refine le_of_tendsto_of_tendsto ht (hl v) ?_
  filter_upwards [hP,v.tendsto_fst.eventually (hx.eventually
    ((hs _).eventually_isUnit h0))] with z hp hz
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ (A.D.pos _).le
  exact neg_le.mpr (by rw [localHeight,neg_sub]; exact hp (hz.map (x z.1).evalOs).ne_zero)

lemma local_count (M : ReductionModel π) (hD : IsClosed D) (hav : genericPoint X ∉ D)
    {s : X.Raw} (hs : B.Reg s) (hu : ∀ c : X, IsUnit (s c) ↔ c ∉ D)
    (m : HeightMetric B) {l : Fibre u F → ℝ}
    (hl : Limits (fun z => localHeight m s x z / A.D.s z) l)
    (v : Fibre u F) : Tendsto (fun z => contact M D x z / A.D.s z) v.val
      (𝓝 (truncated hx A l v)) := by
  obtain ⟨c,hc⟩ := center π x v
  obtain ⟨t,ht⟩ := B.exists_frame' c
  have h := tendsto_nhds_unique (hl v) (frame_limit hx A m (hs _) ((hu _).mpr hav) v hc ht)
  let r := s * t⁻¹.val
  have hr : (1 : X.Line).RegAt c r := by simpa only [mul_inv_cancel] using (hs c).mul ht.inv
  have e (b : X) : IsUnit (r b) ↔ b ∉ D := by
    rw [← hu]
    change IsUnit (s b * (t⁻¹.val b)) ↔ IsUnit (s b)
    exact ⟨fun hi => isUnit_of_mul_isUnit_left hi,fun hi => hi.mul (Pi.isUnit_iff.mp t⁻¹.isUnit b)⟩
  rw [truncated,h]
  exact equation hx A M hD v hc hr.scheme (e c) ((e _).mpr hav)

/-- No hypothesis on the size of the counts is required. -/
theorem boundary_formula (M : ReductionModel π) (nc : NC π D) :
    ∃ l : C(Fibre u F,ℝ), BoundaryFormula hx A M D l := by
  have cuts := cuts_boundary nc.isCartier
  have hu (c : X) : IsUnit (boundarySection D c) ↔ c ∉ D :=
    cuts.isUnit_iff.trans (not_congr (mem_support_boundaryIdeal nc.isClosed))
  have hav := generic_avoid nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have h0 := (hu _).mpr hav
  obtain ⟨_,m,_,_⟩ := heightSpec.exists_height π (boundaryLine D)
  obtain ⟨l,_,hl,_⟩ := metric_limit hx A π m (cuts.reg _) h0
  have nn := effective hx A π cuts.reg h0 m hl
  have loc := local_count hx A M nc.isClosed hav cuts.reg hu m hl
  have hf : ∀ᶠ i in u, Function.HasFiniteSupport (fun w => contact M D x ⟨i,w⟩) :=
    (hx.eventually (nc.isClosed.isOpen_compl.mem_nhds hav)).mono fun i hi =>
      countSpec.finite_local M nc.isClosed (x i) hi
  obtain ⟨g,hi,hg,ht⟩ := A.D.realize hf (fun v => ⟨_,loc v⟩)
  have he : truncated hx A l = ⇑g := funext fun v => tendsto_nhds_unique (loc v) (hg v)
  refine ⟨l,⟨m,hl⟩,nn,loc,?_,?_,?_⟩
  · rw [he]; exact g.continuous
  · rw [he]; exact hi
  · rw [he]
    exact ht.congr fun i => by rw [M.count_eq_mean]; rfl

end ModelCount

end VojtaGVF.Model
