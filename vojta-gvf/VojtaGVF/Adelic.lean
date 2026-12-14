module

public import VojtaGVF.Distribution
public import VojtaGVF.JointHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section Adelic
namespace VojtaGVF.Bounded

variable {I D : Type} {K : I → Type} [∀ i, Field (K i)]
  (v : ∀ i, AbsoluteValue (K i) ℝ) (Y : D → Ultrafilter I)

/-- The ideal of sections vanishing on the specified family of points. -/
def vanishing : Ideal (bounded v) := ⨅ d, kernel v (Y d)

abbrev Restricted := (bounded v) ⧸ vanishing v Y

def restrict : bounded v →+* Restricted v Y := Ideal.Quotient.mk _

def evaluate (d : D) : Restricted v Y →+* H v (Y d) :=
  Ideal.Quotient.lift _ (specialize v (Y d)) (by
    intro a ha
    rw [← norm_eq_zero]
    have hd : a ∈ kernel v (Y d) := (iInf_le (fun d => kernel v (Y d)) d) ha
    exact (norm_specialize _ _ _).trans hd)

def evalComp {E : Type} [Field E] (f : E →+* Restricted v Y) (d : D) : E →+* H v (Y d) :=
  (evaluate v Y d).comp f

lemma evaluate_restrict (d : D) (a : bounded v) :
    evaluate v Y d (restrict v Y a) = specialize v (Y d) a := rfl

lemma evalComp_apply {E : Type} [Field E] (f : E →+* Restricted v Y) (d : D)
    (x : E) (a : bounded v) (h : f x = restrict v Y a) :
    evalComp v Y f d x = specialize v (Y d) a := by
  change evaluate v Y d (f x) = _
  rw [h, evaluate_restrict]

lemma evalComp_log {E : Type} [Field E] (f : E →+* Restricted v Y) (d : D)
    {x : E} (hx : x ≠ 0) (a : bounded v) (h : f x = restrict v Y a) :
    Tendsto (fun i => Real.log (v i (a.val i))) (Y d)
      (𝓝 (Real.log ‖evalComp v Y f d x‖)) := by
  have he := evalComp_apply v Y f d x a h
  have ht := specialize_lim v (Y d) a
  rw [← he] at ht
  exact ht.log (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hx))

lemma ext_restricted {a b : bounded v} (h : ∀ d, ∀ᶠ i in Y d, a.val i = b.val i) :
    restrict v Y a = restrict v Y b := by
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_iInf.mpr
  intro d
  rw [mem_kernel]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h d] with i hi
  simp [hi]

end VojtaGVF.Bounded

namespace VojtaGVF.Adelic
open Distribution

variable {ι E J : Type} {F : ι → Type}
  [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}

abbrev Site (F : ι → Type) [∀ i, Field (F i)] := Σ i, Place (F i)
abbrev Fibre (u : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)] :=
  Spot u (fun i => Place (F i))

scoped instance : MeasurableSpace (Fibre u F) := borel _
scoped instance : BorelSpace (Fibre u F) := ⟨rfl⟩

def weight (z : Site F) := z.2.weight

def evalLog (X : ∀ i, F i) (z : Site F) := Real.log (z.2.abv (X z.1))

/-- An adelic space with the same measured fibre for the field and
any previously prescribed countable set of local tests. -/
structure System (u : Ultrafilter ι) (H : ι → ℝ) (φ : E →+* Ultrafield u F) where
  growth : Tendsto H u atTop
  D : Layer u H (weight (F := F))
  logs : ∀ x, Controlled u D.s (evalLog (φ x).rep)
  ints : ∀ n : ℕ, Controlled u D.s (fun z => H z.1 * evalLog n z)

lemma finiteBudget {f : Site F → ℝ}
    (hf : ∀ i, Function.HasFiniteSupport (fun x => f ⟨i,x⟩))
    (hh : Tendsto H u atTop)
    (hb : ∃ C, ∀ᶠ i in u, (∑ᶠ x, x.weight * |f ⟨i,x⟩|) ≤ C * H i) :
    Budget u H weight f := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hC,hh.eventually (eventually_ge_atTop 0)] with i hi h0
  have hfin : Function.HasFiniteSupport (fun x => weight ⟨i,x⟩ * |f ⟨i,x⟩|) :=
    (hf i).subset fun x hx hz => hx (by simp [hz])
  exact ⟨summable_of_hasFiniteSupport hfin,(tsum_eq_finsum hfin).trans_le
    (hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0))⟩

/-- Construction with optional additional summable costs. -/
theorem construct [Countable E] [Countable J] (hh : Tendsto H u atTop)
    (φ : E →+* Ultrafield u F)
    (hb : ∀ x, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    (f : J → Site F → ℝ) (hf : ∀ j, Budget u H weight (f j)) :
    ∃ A : System u H φ, ∀ j, Controlled u A.D.s (f j) := by
  let c : E ⊕ ℕ ⊕ J → Site F → ℝ := Sum.elim (fun x => evalLog (φ x).rep)
    (Sum.elim (fun n z => H z.1 * evalLog n z) f)
  have hc (k) : Budget u H weight (c k) := by
    rcases k with x|n|j
    · apply finiteBudget (fun i => Place.hasFiniteSupport_log ((φ x).rep i)) hh
      obtain ⟨C,hC⟩ := hb x
      refine ⟨2*C,?_⟩
      filter_upwards [hC] with i hi
      simp only [c,Sum.elim_inl,evalLog,abs_log_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by norm_num)
    · apply finiteBudget (fun i => (Place.hasFiniteSupport_log (n : F i)).subset
        (Function.support_mul_subset_right ..)) hh
      refine ⟨2 * height (n : ℚ),?_⟩
      filter_upwards [hh.eventually (eventually_ge_atTop 0)] with i hi
      simp only [c,Sum.elim_inr,Sum.elim_inl,evalLog,Pi.natCast_apply,
        abs_mul,abs_of_nonneg hi,mul_left_comm _ (H i),← mul_finsum]
      rw [abs_log_sum (n : F i),← height_map (algebraMap ℚ (F i)) (n : ℚ),map_natCast,mul_comm]
    · exact hf j
  obtain ⟨D,ctrl⟩ := scaled_measure hh (b := weight) (fun z => z.2.weight_pos) c hc
  exact ⟨⟨hh,D,fun x => ctrl (.inl x),fun n => ctrl (.inr (.inl n))⟩,
    fun j => ctrl (.inr (.inr j))⟩

namespace System

variable (A : System u H φ)

/-- The limiting logarithm, with Lean's value 0 at the zero element. -/
def log (x : E) : C(Fibre u F,ℝ) := (A.D.integral _ (A.logs x)).choose

theorem log_integrable (x : E) : Integrable (A.log x) A.D.μ :=
  (A.D.integral _ (A.logs x)).choose_spec.1

theorem log_limit (v : Fibre u F) {x : E} {X} (hX : Ultrafield.mk X = φ x) :
    Tendsto (fun z : Site F => evalLog X z / A.D.s z) v.val (𝓝 (A.log x v)) := by
  refine ((A.D.integral _ (A.logs x)).choose_spec.2.1 v).congr' ?_
  filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
  simp only [evalLog,hz]

theorem nat_limit (v : Fibre u F) (n : ℕ) :
    Tendsto (fun z : Site F => evalLog n z / A.D.s z) v.val (𝓝 0) := by
  obtain ⟨_,_,ht,_⟩ := A.D.integral _ (A.ints n)
  have hg := A.growth.comp v.tendsto_fst
  refine ((ht v).div_atTop hg).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with z hz
  simp only [Function.comp_apply] at hz ⊢
  rw [div_right_comm,mul_div_cancel_left₀ _ hz.ne']

theorem nat_zero (v : Fibre u F) (n : ℕ) : A.log n v = 0 :=
  tendsto_nhds_unique (A.log_limit v (x := (n : E)) (X := (n : ∀ i, F i)) (by simp)) (A.nat_limit v n)

theorem formula (x : E) : ∫ v, A.log x v ∂A.D.μ = 0 := by
  refine tendsto_nhds_unique (A.D.integral _ (A.logs x)).choose_spec.2.2
    (tendsto_const_nhds.congr fun i => ?_)
  have hf : Function.HasFiniteSupport (fun w : Place (F i) => w.weight *
      Real.log (w.abv ((φ x).rep i))) :=
    (Place.hasFiniteSupport_log ((φ x).rep i)).mul_right _
  simp only [weight,evalLog,tsum_eq_finsum hf,Place.product_formula,zero_div]

abbrev components := Places.family (F := fun z : Site F => F z.1) (fun z => z.2) A.D.pos

abbrev residue (v : Fibre u F) := Bounded.H A.components v.val

/-- The change max(1,s) at infinity disappears uniformly in all places on
a single large set of stages. -/
theorem unclamped :
    ∀ᶠ i in u, ∀ w : Place (F i), Places.den w (A.D.s ⟨i,w⟩) = A.D.s ⟨i,w⟩ :=
  Distribution.uniform (u := u) (α := fun i => Place (F i))
    (p := fun z => Places.den z.2 (A.D.s z) = A.D.s z)
    fun v => Places.den_eventually (F := fun z : Site F => F z.1)
      (fun z => z.2) A.D.pos v.val (A.nat_limit v 2)

/-- The diagonal map before discarding bad stages. -/
def localImage (x : E) (z : Site F) :=
  Places.into z.2 (A.D.pos z) ((φ x).rep z.1)

/-- The representative agrees at *all* places of a large set of
stages. The set is allowed to depend on the single element x. -/
def Represents (x : E) (b : bounded A.components) : Prop :=
  ∀ᶠ i in u, ∀ w, b.val ⟨i,w⟩ = A.localImage x ⟨i,w⟩

lemma localImage_bound (x : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in u, ∀ w, A.components ⟨i,w⟩ (A.localImage x ⟨i,w⟩) ≤ C := by
  obtain ⟨C,hC,h⟩ := A.logs x
  refine ⟨Real.exp C, Real.one_le_exp_iff.mpr hC, ?_⟩
  filter_upwards [A.unclamped,h] with i hi hb w
  refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
  change Real.log (Places.localNorm w _ (Places.into w _ ((φ x).rep i))) ≤ _
  rw [Places.into_norm, Places.log_scaled,hi,div_le_iff₀ (A.D.pos ⟨i,w⟩)]
  exact (le_abs_self _).trans (hb w)

/-- A nonzero element can be lifted to a *unit of the entire product
ring*. We make it and its inverse 1 outside the same large set. -/
theorem lift (x : E) : ∃ b : bounded A.components, A.Represents x b ∧ (x ≠ 0 → IsUnit b) := by
  classical
  by_cases hx : x = 0
  · refine ⟨0,?_,fun h => (h hx).elim⟩
    subst x
    filter_upwards [Ultrafield.mk_eq_zero.mp ((Ultrafield.mk_rep _).trans (map_zero φ))]
      with i hi w
    change _ = Places.into w (A.D.pos ⟨i,w⟩) ((φ 0).rep i)
    rw [hi,map_zero]
    rfl
  obtain ⟨C,hC,h⟩ := A.localImage_bound x
  obtain ⟨D,hD,k⟩ := A.localImage_bound x⁻¹
  have he : ∀ᶠ i in u, (φ x).rep i * (φ x⁻¹).rep i = 1 := by
    have ht : Ultrafield.mk (u := u) ((φ x).rep * (φ x⁻¹).rep) =
        Ultrafield.mk (u := u) (F := F) 1 := by
      rw [map_mul,Ultrafield.mk_rep,Ultrafield.mk_rep,← map_mul, mul_inv_cancel₀ hx,map_one,map_one]
    exact Ultrafield.mk_eq_mk.mp ht
  let ok (i : ι) := (∀ w, A.components ⟨i,w⟩ (A.localImage x ⟨i,w⟩) ≤ C) ∧
    (∀ w, A.components ⟨i,w⟩ (A.localImage x⁻¹ ⟨i,w⟩) ≤ D) ∧
    (φ x).rep i * (φ x⁻¹).rep i = 1
  have ho : ∀ᶠ i in u, ok i := h.and (k.and he)
  let f (a : E) (z : Site F) := if ok z.1 then A.localImage a z else 1
  let b : bounded A.components := ⟨f x,C,fun z => by
    by_cases hz : ok z.1
    · unfold f; rw [ite_eq_left hz]; exact hz.1 _
    · unfold f; rw [ite_eq_right hz,map_one]; exact hC⟩
  let d : bounded A.components := ⟨f x⁻¹,D,fun z => by
    by_cases hz : ok z.1
    · unfold f; rw [ite_eq_left hz]; exact hz.2.1 _
    · unfold f; rw [ite_eq_right hz,map_one]; exact hD⟩
  have hb : A.Represents x b := ho.mono fun i hi _ => ite_eq_left hi
  refine ⟨b,hb,fun _ => IsUnit.of_mul_eq_one d ?_⟩
  apply Subtype.ext
  funext z
  change f x z * f x⁻¹ z = 1
  by_cases hz : ok z.1
  · unfold f; rw [ite_eq_left hz,ite_eq_left hz,localImage,localImage,← map_mul,hz.2.2,map_one]
  · simp [f,hz]

def diagonal (x : E) : bounded A.components := (A.lift x).choose

lemma represents (x : E) : A.Represents x (A.diagonal x) := (A.lift x).choose_spec.1

theorem diagonal_unit {x : E} (hx : x ≠ 0) : IsUnit (A.diagonal x) :=
  (A.lift x).choose_spec.2 hx

abbrev restrictFibre := Bounded.restrict A.components (fun b : Fibre u F => b.val)

variable {A} {x y : E} {b d : bounded A.components}

theorem Represents.eq (hb : A.Represents x b) (hd : A.Represents x d) :
    A.restrictFibre b = A.restrictFibre d := by
  apply Bounded.ext_restricted
  intro v
  filter_upwards [v.tendsto_fst.eventually (hb.and hd)] with z hz
  exact (hz.1 z.2).trans (hz.2 z.2).symm

lemma Represents.add (hb : A.Represents x b) (hd : A.Represents y d) :
    A.Represents (x+y) (b+d) := by
  have he : Ultrafield.mk ((φ x).rep + (φ y).rep) = φ (x+y) := by
    rw [map_add,Ultrafield.mk_rep,Ultrafield.mk_rep,map_add]
  filter_upwards [hb,hd,Ultrafield.mk_eq_iff.mp he] with i hx hy hi w
  change b.val ⟨i,w⟩ + d.val ⟨i,w⟩ = _
  rw [hx,hy,localImage,localImage,localImage,← map_add]
  exact congrArg (Places.into w (A.D.pos ⟨i,w⟩)) hi

lemma Represents.mul (hb : A.Represents x b) (hd : A.Represents y d) :
    A.Represents (x*y) (b*d) := by
  have he : Ultrafield.mk ((φ x).rep * (φ y).rep) = φ (x*y) := by
    rw [map_mul,Ultrafield.mk_rep,Ultrafield.mk_rep,map_mul]
  filter_upwards [hb,hd,Ultrafield.mk_eq_iff.mp he] with i hx hy hi w
  change b.val ⟨i,w⟩ * d.val ⟨i,w⟩ = _
  rw [hx,hy,localImage,localImage,localImage,← map_mul]
  exact congrArg (Places.into w (A.D.pos ⟨i,w⟩)) hi

variable (A)

lemma represents_one : A.Represents 1 1 := by
  have he : Ultrafield.mk (u := u) (F := F) 1 = φ 1 := by simp
  filter_upwards [Ultrafield.mk_eq_iff.mp he] with i hi w
  change (1 : _) = Places.into w (A.D.pos ⟨i,w⟩) ((φ 1).rep i)
  rw [← hi, Pi.one_apply,map_one]

lemma represents_zero : A.Represents 0 0 := by
  have he : Ultrafield.mk (u := u) (F := F) 0 = φ 0 := by simp
  filter_upwards [Ultrafield.mk_eq_iff.mp he] with i hi w
  change (0 : _) = Places.into w (A.D.pos ⟨i,w⟩) ((φ 0).rep i)
  rw [← hi,Pi.zero_apply,map_zero]

/-- Algebraic operations on the representatives hold after restriction
to the fibre. This is a genuine homomorphism to a single quotient. -/
def sectionMap : E →+* Bounded.Restricted A.components (fun b : Fibre u F => b.val) where
  toFun x := A.restrictFibre (A.diagonal x)
  map_one' := ((A.represents 1).eq A.represents_one).trans (map_one _)
  map_zero' := ((A.represents 0).eq A.represents_zero).trans (map_zero _)
  map_add' x y := ((A.represents _).eq
    ((A.represents x).add (A.represents y))).trans (map_add A.restrictFibre _ _)
  map_mul' x y := ((A.represents _).eq
    ((A.represents x).mul (A.represents y))).trans (map_mul A.restrictFibre _ _)

local notation "Res" v:arg =>
  Bounded.H (System.components A) ((fun b : Fibre u F => b.val) v)

/-- Evaluation of the same section map at each point of the fibre. -/
def embed (v : Fibre u F) :=
  Bounded.evalComp A.components (fun b : Fibre u F => b.val) A.sectionMap v

theorem embed_log (v : Fibre u F) (x : E) :
    Real.log ‖A.embed v x‖ = A.log x v := by
  by_cases hx : x = 0
  · subst x
    simpa using A.nat_zero v 0 |>.symm
  have hl := Bounded.evalComp_log A.components (fun b : Fibre u F => b.val)
    A.sectionMap v hx (A.diagonal x) rfl
  apply tendsto_nhds_unique hl
  refine (A.log_limit v (x := x) (Ultrafield.mk_rep _)).congr' ?_
  filter_upwards [v.tendsto_fst.eventually ((A.represents x).and A.unclamped)] with z hz
  rw [hz.1 z.2,localImage]
  change _ = Real.log (Places.localNorm z.2 _ (Places.into z.2 _ ((φ x).rep z.1)))
  rw [Places.into_norm, Places.log_scaled, hz.2 z.2]
  rfl

/-- Vanishing on the fibre is equivalent to uniform convergence at
all places on each large set of stages, with the stage set allowed to
depend on the tolerance. -/
theorem vanishing_iff (b : bounded A.components) :
    b ∈ Bounded.vanishing A.components (fun v : Fibre u F => v.val) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∀ w : Place (F i),
        A.components ⟨i,w⟩ (b.val ⟨i,w⟩) < ε := by
  rw [Bounded.vanishing, Ideal.mem_iInf]
  simp only [Bounded.mem_kernel]
  constructor
  · intro h ε he
    exact Distribution.uniform (u := u) (α := fun i => Place (F i))
      (p := fun z => A.components z (b.val z) < ε) (fun v => (h v).eventually (gt_mem_nhds he))
  · intro h v
    refine tendsto_order.mpr ⟨fun ε he => .of_forall (fun z => he.trans_le
      ((A.components z).nonneg _)), fun ε he => ?_⟩
    exact (v.tendsto_fst.eventually (h ε he)).mono (fun z hz => hz z.2)

def abs (v : Fibre u F) : AbsoluteValue E ℝ :=
  (NormedField.toAbsoluteValue (Res v)).comp (A.embed v).injective

theorem log_abs (v : Fibre u F) (x : E) : Real.log (A.abs v x) = A.log x v :=
  A.embed_log v x

theorem trivial (v : Fibre u F) (n : ℕ) (hn : n ≠ 0) : A.abs v (n : E) = 1 := by
  let : CharZero E := φ.charZero
  rw [← Real.exp_log ((A.abs v).pos (Nat.cast_ne_zero.mpr hn)),A.log_abs,A.nat_zero,Real.exp_zero]

theorem ultrametric (v : Fibre u F) : IsUltrametricDist (Res v) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [← map_natCast (A.embed v) n]
  exact (A.trivial v n hn).le

private lemma nonarch_comp {K : Type} [NormedField K] (hu : IsUltrametricDist K)
    (e : E →+* K) : IsNonarchimedean ((NormedField.toAbsoluteValue K).comp e.injective) := by
  intro x y
  change ‖e (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem nonarch (v : Fibre u F) : IsNonarchimedean (A.abs v) :=
  nonarch_comp (A.ultrametric v) (A.embed v)

def gvf [Countable E] : GloballyValuedField E (Fibre u F) where
  μ := A.D.μ
  abs := A.abs
  nonarch := A.nonarch
  integrable x := by simpa only [A.log_abs] using A.log_integrable x
  prod_eq x := by simp only [A.log_abs,A.formula]
  small := .inl inferInstance

end System
end VojtaGVF.Adelic

end Adelic

section Compatibility
namespace VojtaGVF.Adelic
open Distribution

variable {ι E J : Type} {F : ι → Type}
  [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}

/-!
The OAI interface uses finsums. Restrict its class of admissible test
functions to a finite set of places per stage. This affects neither the
positive scale s nor the measure, and the original summable integral
formula is still available for all of the other prescribed functions.
-/

namespace System

variable (A : System u H φ)

theorem mask [Countable E] :
    ∃ ρ : Site F → ℝ, (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ A.D.s z) ∧
      (∀ i, Function.HasFiniteSupport (fun x => ρ ⟨i,x⟩)) ∧
      ∀ x, Controlled u ρ (evalLog (φ x).rep) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat E
  let S (i : ι) := ⋃ n : Fin ⌊H i⌋₊,
    Function.support (fun w : Place (F i) => Real.log (w.abv ((φ (e n)).rep i)))
  have hS i : (S i).Finite := Set.finite_iUnion fun _ => Place.hasFiniteSupport_log _
  let ρ (z : Site F) := if z.2 ∈ S z.1 then A.D.s z else 0
  refine ⟨ρ,?_,?_,?_,?_⟩
  · intro z
    unfold ρ
    split <;> first | exact le_rfl | exact (A.D.pos _).le
  · intro z
    unfold ρ
    split <;> first | exact le_rfl | exact (A.D.pos _).le
  · intro i
    exact (hS i).subset (fun _ h => of_not_not fun hx => h (ite_eq_right hx))
  · intro x
    obtain ⟨m,rfl⟩ := he x
    obtain ⟨C,hC,h⟩ := A.logs (e m)
    refine ⟨C,hC,?_⟩
    filter_upwards [h,(tendsto_nat_floor_atTop.comp A.growth).eventually
      (eventually_gt_atTop m)] with i hi hmi w
    by_cases hw : w ∈ S i
    · simp only [ρ,ite_eq_left hw]
      exact hi w
    · have hz : evalLog (φ (e m)).rep ⟨i,w⟩ = 0 :=
        of_not_not fun hne => hw (Set.mem_iUnion.mpr ⟨⟨m,hmi⟩,hne⟩)
      simp [ρ,hw,hz]

def price (v : Fibre u F) :=
  (Ultrafilter.extend (fun z : Site F => ENNReal.ofReal (step z.2 / A.D.s z)) v.val).toReal

lemma price_limit (v : Fibre u F) :
    Tendsto (fun z : Site F => step z.2 / A.D.s z) v.val (𝓝 (A.price v)) ∨
      A.price v = 0 ∧ Tendsto (fun z : Site F => step z.2 / A.D.s z) v.val atTop := by
  let f (z : Site F) := ENNReal.ofReal (step z.2 / A.D.s z)
  have h : Tendsto f v.val (𝓝 (Ultrafilter.extend f v.val)) :=
    ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : Ultrafilter.extend f v.val = ⊤
  · rw [ht] at h
    refine Or.inr ⟨congrArg ENNReal.toReal ht, tendsto_atTop.mpr fun r => ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr => (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z =>
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (A.D.pos z).le))

/-- The exact OAI arithmetic limit interface on the spectral fibre. -/
def asLimit [Countable E] : ArithmeticLimit u H F φ where
  V := Fibre u F
  G := A.gvf
  spot := Subtype.val
  proj v := v.tendsto_fst
  scl := A.D.s
  scl_pos := A.D.pos
  τ := A.price
  τ_nonneg _ := ENNReal.toReal_nonneg
  τ_meas := ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend
    (fun z : Site F => ENNReal.ofReal (step z.2 / A.D.s z))).comp continuous_subtype_val).measurable
  τ_lim := A.price_limit
  ρ := A.mask.choose
  ρ_nonneg := A.mask.choose_spec.1
  ctrl := by
    intro x X hX
    obtain ⟨C,hC,h⟩ := A.mask.choose_spec.2.2.2 x
    refine ⟨C,hC,?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX,h] with i hi hi' w
    rw [hi]
    exact hi' w
  val_lim := by
    intro v x X hX
    change Tendsto (fun z : Site F => evalLog X z / A.D.s z) v.val (𝓝 (Real.log (A.abs v x)))
    rw [A.log_abs]
    exact A.log_limit v hX
  trivial_nat := A.trivial
  integral := by
    rintro d ⟨C,hC,h⟩
    have he : Controlled u A.D.s d := ⟨C,hC,h.mono fun _ hi w =>
      (hi w).trans (mul_le_mul_of_nonneg_left (A.mask.choose_spec.2.1 _) hC)⟩
    obtain ⟨g,hg,hl,ht⟩ := A.D.integral _ he
    refine ⟨g,hg,hl,ht.congr' ?_⟩
    filter_upwards [h] with i hi
    apply congrArg (· / H i)
    apply tsum_eq_finsum
    exact (A.mask.choose_spec.2.2.1 i).subset (fun x hx hz => by
      change A.mask.choose ⟨i,x⟩ = 0 at hz
      have hd := hi x
      rw [hz,mul_zero,abs_nonpos_iff] at hd
      exact hx (by simp [hd]))

/-- The same measure integrates the projective height and every prescribed
additional test. -/
theorem heights [Countable E] {B : Type} [Fintype B] {x : B → E}
    (hx : x ≠ 0) {X : B → ∀ i, F i} (hX : ∀ j, Ultrafield.mk (X j) = φ (x j)) :
    Integrable (fun v => logMax (A.abs v) x) A.D.μ ∧
    Tendsto (fun i => projectiveHeight (fun j => X j i) / H i) u
      (𝓝 (∫ v, logMax (A.abs v) x ∂A.D.μ)) :=
  (Joint.heightIntegral A.asLimit hx hX).imp_right And.left

end System

theorem ordinary [Countable E] (hh : Tendsto H u atTop) (φ : E →+* Ultrafield u F)
    (hb : ∀ x, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i) :
    Nonempty (System u H φ) :=
  (construct hh φ hb (fun i : Empty => i.elim) (fun i => i.elim)).nonempty

end VojtaGVF.Adelic

end Compatibility
