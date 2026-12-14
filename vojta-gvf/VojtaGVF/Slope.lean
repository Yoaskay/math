module

public import VojtaGVF.IntrinsicBound
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Cotangent

section LogSection
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open Adelic Sequences Joint Intrinsic

variable {ι I J : Type} {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn]
  {r : ℕ} {T B : X.Line} {D : Set X} {w : Fin r → Ω[X.Fn⁄ℚ]}

/-- A local logarithmic wedge in the function field. Outside D only
units are used. At points of D we permit any regular nonzero factors.
The condition is imposed at all scheme points, including codimension one. -/
def generators (D : Set X) (y : X) (r : ℕ) : Set (Form X.Fn r) :=
  {p | ∃ x : Fin r → X.Fn, (∀ i, x i ≠ 0 ∧ x i ∈ X.fnLocal y ∧
      (y ∉ D → (x i)⁻¹ ∈ X.fnLocal y)) ∧
    p = Wedge.wedge X.Fn r (fun i => dlog ℚ (x i))}

/-- In a local frame of the determinant line T, the decomposable rational
form is an integral sum of logarithmic wedges. -/
def LogSection (T : X.Line) (D : Set X) (w : Fin r → Ω[X.Fn⁄ℚ]) : Prop :=
  ∀ y, (T.coeff y)⁻¹ • Wedge.wedge X.Fn r w ∈ Submodule.span (X.fnLocal y) (generators D y r)

variable {E : Type} [Field E] [CharZero E] [Algebra X.Fn E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ)
  (v : A.V)

local notation "N" => A.G.abs v
local notation "θ" => algebraMap X.Fn E

omit [CharZero X.Fn] [CharZero E] in
/-- A local frame at a centre bounds the ratio of two maxima. -/
lemma compare [Fintype I] [Fintype J] {a : I → X.Raw} {b : J → X.Raw}
    (ha : B.Generates a) (hb : (B * T).Generates b) {y : X}
    (hy : ∀ x ∈ X.fnLocal y, N (θ x) ≤ 1) :
    logMax N (θ ∘ X.atGen ∘ b) - logMax N (θ ∘ X.atGen ∘ a) ≤ Real.log (N (θ (T.coeff y)⁻¹)) := by
  obtain ⟨i,hi⟩ := ha.exists_isUnit y
  have hn := (ha.reg i y).atGen_ne_zero hi
  refine SmallField.ratio_le _ (i := i) ((map_ne_zero θ).mpr hn)
    (map_ne θ (SmallField.coordinates_ne_zero hb)) ((map_ne_zero θ).mpr
      (inv_ne_zero (T.coeff_ne_zero _))) (fun j => ?_)
  simp only [Function.comp_apply,← map_mul,← map_div₀]
  apply hy
  have he : X.atGen (b j) / (X.atGen (a i) * (T.coeff y)⁻¹) =
      X.toFn y (b j y) / X.toFn y (a i y) := by
    rw [(hb.reg j y).toFn,(ha.reg i y).toFn,LineBundle.coeff_mul,mul_assoc,
      mul_div_mul_left _ _ (B.coeff_ne_zero _),div_mul_eq_div_div,div_inv_eq_mul,mul_div_assoc,mul_comm]
  rw [he,div_eq_mul_inv]
  exact mul_mem (X.toFn_mem ..) (X.toFn_inv_mem hi)

lemma LogSection.bound (g : LogSection T D w) {y : X}
    (hy : ∀ x ∈ X.fnLocal y, N (θ x) ≤ 1) {q : ℝ} (hq : 0 ≤ q) {t : E}
    (paid : 0 < A.τ v → y ∈ D → N t = Real.exp (- A.τ v) ∧ A.τ v ≤ q)
    {d : Fin r → Tangent E} (hd : ∀ i, Ball A v (d i)) :
    N (θ (T.coeff y)⁻¹) * N (tensor E w d) ≤ Real.exp q := by
  rw [tensor_apply,← map_mul,← smul_eq_mul,← LinearMap.map_smulₛₗ]
  refine span_bound A v hy ?_ (g y)
  rintro _ ⟨x,hx,rfl⟩
  refine wedge_le A v hd x hq (t := t) (fun hv h => paid hv ?_)
  by_contra hn
  apply h
  intro i
  have hl := hy _ ((hx i).2.2 hn)
  rw [map_inv₀,map_inv₀,inv_le_one₀ ((A.G.abs v).pos ((map_ne_zero θ).mpr (hx i).1))] at hl
  exact (hy _ (hx i).2.1).antisymm hl

end LogSection

section SpotContact
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open Adelic Sequences Joint Intrinsic

variable {ι I J : Type} {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn]
  {r : ℕ} {T B : X.Line} {D : Set X} {w : Fin r → Ω[X.Fn⁄ℚ]}

variable {E : Type} [Field E] [CharZero E] [Algebra X.Fn E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ)
  (v : A.V) (π : X ⟶ Sp ℚ) [IsProper π] (e : Equations D)

local notation "N" => A.G.abs v
local notation "θ" => algebraMap X.Fn E

omit [CharZero X.Fn] in
lemma equations_ne (hD : genericPoint X ∉ D) : X.atGen ∘ e.b ≠ 0 := by
  have h : genericPoint X ∉ zeros e.b := by rwa [e.support]
  obtain ⟨i,hi⟩ := not_not.mp h
  exact fun he => (e.reg i _).atGen_ne_zero hi (congrFun he i)

def localOrder (e : Equations D) :=
  logMax N (θ ∘ X.atGen ∘ e.a) - logMax N (θ ∘ X.atGen ∘ e.b)

include π in
/-- The valuation whose centre we use is the restriction from the
enlarged field. Its centre lies on the support iff contact is positive. -/
lemma centre (hD : genericPoint X ∉ D) :
    ∃ y : X, (∀ x ∈ X.fnLocal y, N (θ x) ≤ 1) ∧ (y ∈ D ↔ 0 < localOrder A v e) := by
  classical
  let f : AbsoluteValue X.Fn ℝ := (A.G.abs v).comp (algebraMap X.Fn E).injective
  have hf : IsNonarchimedean f := by
    intro x y
    change N (θ (x+y)) ≤ max (N (θ x)) (N (θ y))
    rw [map_add]
    exact A.G.nonarch v _ _
  let O := (Gauss.toValuation f hf).valuationSubring
  have hq (q : ℚ) : π.spFn q ∈ O := by
    change N (θ (π.spFn q)) ≤ 1
    rw [← Rat.cast_id q,map_ratCast,map_ratCast]
    exact rational_le A v q
  obtain ⟨p,hp⟩ := π.extends_ptFn O hq
  refine ⟨p.support,?_,?_⟩
  · have he : (algebraMap O X.Fn).comp p.evalOs = X.toFn p.support := by
      apply X.ptOs_map_injective
      rw [← Scheme.pt.map_map,p.ptOs_map_evalOs,hp,X.map_toFn]
    rintro _ ⟨a,rfl⟩
    rw [← he]
    exact (p.evalOs a).property
  · let s := Finset.univ.image (X.atGen ∘ e.a) ∪ Finset.univ.image (X.atGen ∘ e.b)
    have h : Matches (RingHom.id _) s f O := by
      intro x y _ _ hy
      change f x ≤ f y ↔ f (x / y) ≤ 1
      rw [map_div₀,div_le_one (f.pos hy)]
    have h₁ := h.lift (SmallField.coordinates_ne_zero e.gen) (equations_ne e hD)
      (a := X.atGen ∘ e.a) (b := X.atGen ∘ e.b) rfl rfl (by simp [s]) (by simp [s])
    have h₂ := frame_iff p hp e.gen e.reg
    rw [show X.ptFn.eval = X.atGen from RingHom.ext X.eval_ptFn] at h₂
    have h₃ : p.support ∈ D ↔ ¬ ∃ j, IsUnit (e.b j p.support) :=
      (Set.ext_iff.mp e.support p.support).symm
    rw [h₃,← h₂,← h₁,not_le,localOrder,sub_pos]
    rfl

def charge (e : Equations D) := cutoff (localOrder A v e) (gap A v)

omit [CharZero E] [CharZero X.Fn] in
lemma charge_eq (hD : genericPoint X ∉ D) (hc : 0 < localOrder A v e) (hv : 0 < A.τ v) :
    charge A v e = A.τ v := by
  have g {U : Type} [Fintype U] {a : U → E} (ha : a ≠ 0) :=
    logMaxTest A ha (X := fun i => (φ (a i)).rep) (fun _ => Ultrafield.mk_rep _)
  have h := (g (map_ne θ (SmallField.coordinates_ne_zero e.gen))).sub
    (g (map_ne θ (equations_ne e hD)))
  unfold localOrder at hc
  rw [charge,localOrder,h.cut_eq,ite_eq_left hc,price_eq A v hv]

end SpotContact

section IntegralWedge
open MeasureTheory Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open Adelic Sequences Joint Intrinsic

variable {ι I J : Type} {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn]
  {r : ℕ} {T B : X.Line} {D : Set X} {w : Fin r → Ω[X.Fn⁄ℚ]}

variable {E : Type} [Field E] [CharZero E] [Algebra X.Fn E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ)
  (v : A.V) (π : X ⟶ Sp ℚ) [IsProper π] (e : Equations D)

local notation "N" => A.G.abs v
local notation "θ" => algebraMap X.Fn E

variable [Fintype I] [Fintype J] {a : I → X.Raw} {b : J → X.Raw}
  {t : E}

def cost (e : Equations D) (a : I → X.Raw) (b : J → X.Raw) :=
  charge A v e - (logMax N (θ ∘ X.atGen ∘ b) - logMax N (θ ∘ X.atGen ∘ a))

def MarkedEquations (t : E) (e : Equations D) :=
  Pins A t (Sum.elim (θ ∘ X.atGen ∘ e.a) (θ ∘ X.atGen ∘ e.b))

include π in
lemma cost_le (hD : genericPoint X ∉ D) (hp : MarkedEquations A t e)
    (ha : B.Generates a) (hb : (B * T).Generates b) (g : LogSection T D w)
    {d : Fin r → Tangent E} (hd : ∀ i, Ball A v (d i)) :
    N (tensor E w d) ≤ Real.exp (cost A v e a b) := by
  obtain ⟨y,hy,h⟩ := centre A v π e hD
  have hg := LogSection.bound A v g hy (q := charge A v e) ENNReal.toReal_nonneg
    (t := t) (fun hv hy' => ⟨Pins.contact A v hp
      (map_ne θ (SmallField.coordinates_ne_zero e.gen)) (map_ne θ (equations_ne e hD)) hv
      (h.mp hy'),(charge_eq A v e hD (h.mp hy') hv).ge⟩) hd
  let s := θ (T.coeff y)⁻¹
  have hs : 0 < N s := (A.G.abs v).pos ((map_ne_zero θ).mpr (inv_ne_zero (T.coeff_ne_zero y)))
  apply le_trans _ (Real.exp_le_exp.mpr (sub_le_sub_left (compare A v ha hb hy) (charge A v e)))
  rw [Real.exp_sub,Real.exp_log hs,le_div_iff₀ hs,mul_comm]
  exact hg

def mean {U : Type} (a : U → X.Raw) :=
  ∫ v, logMax (A.G.abs v) (θ ∘ X.atGen ∘ a) ∂A.G.μ

include π in
/-- The determinant bound on the measured space. No slope or residue
inequality is assumed. -/
theorem integral [Algebra.EssFiniteType ℚ E] (jac : A.Jacobian)
    (hD : genericPoint X ∉ D) (hp : MarkedEquations A t e)
    (ha : B.Generates a) (hb : (B * T).Generates b)
    (hw : LinearIndependent X.Fn w) (g : LogSection T D w) :
    mean A b - mean A a ≤ ∫ v, charge A v e ∂A.G.μ := by
  have := countableField E
  have : FiniteDimensional E (Derivation ℚ E E) :=
    FiniteDimensional.of_injective (dual E).toLinearMap (dual E).injective
  obtain ⟨steps,hj⟩ := jac (RingHom.id E) (rationalImage φ)
  have test' {U : Type} [Fintype U] {x : U → E} (hx : x ≠ 0) :=
    logMaxTest A hx (X := fun i => (φ (x i)).rep) (fun _ => Ultrafield.mk_rep _)
  have ih {U : Type} [Fintype U] {x : U → E} (hx : x ≠ 0) :=
    (heightIntegral A hx (X := fun i => (φ (x i)).rep) (fun _ => Ultrafield.mk_rep _)).1
  have ia := ih (map_ne θ (SmallField.coordinates_ne_zero ha))
  have ib := ih (map_ne θ (SmallField.coordinates_ne_zero hb))
  have ic : Integrable (fun v => charge A v e) A.G.μ :=
    (countIntegral ((test' (map_ne θ (SmallField.coordinates_ne_zero e.gen))).sub
      (test' (map_ne θ (equations_ne e hD))))).1
  have h : 0 ≤ ∫ v, cost A v e a b ∂A.G.μ :=
    tensorBound InvariantTheory.tensorPrinciple dlogIsometry E A.V ℚ
      (ArithmeticLimit.restrict A.G (RingHom.id E)) A.τ (.of_forall (rational_le A))
      steps hj _ (tensor E w) (tensor_ne E hw) _ (ic.sub (ib.sub ia))
      (.of_forall fun v d hd => cost_le A v π e hD hp ha hb g hd)
  unfold cost at h
  have he := integral_sub ic (ib.sub ia)
  simp only [Pi.sub_apply] at he
  rw [he,integral_sub ib ia] at h
  exact sub_nonneg.mp h

end IntegralWedge

section Slope
open MeasureTheory Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open Adelic Sequences Joint Intrinsic

variable {ι I J : Type} {X : Scheme.{0}} [IsIntegral X] [CharZero X.Fn]
  {r : ℕ} {T B : X.Line} {D : Set X} {w : Fin r → Ω[X.Fn⁄ℚ]}

variable {E : Type} [Field E] [CharZero E] [Algebra X.Fn E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ)
  (v : A.V) (π : X ⟶ Sp ℚ) [IsProjective π] (e : Equations D)

local notation "N" => A.G.abs v
local notation "θ" => algebraMap X.Fn E

variable (hh : Tendsto H u atTop) (z : X.pt (Global.L (Rational ι) hh))
  (hz : z.support = genericPoint X)
  (he : ∀ s : X.Raw, Ultrafield.mk (z.eval s).val.rep = φ (algebraMap X.Fn E (X.atGen s)))

include he in
omit [CharZero E] [CharZero X.Fn] in
lemma mean_eq [Fintype I] {a : I → X.Raw} (ha : B.Generates a) :
    mean A a = secHeight z a :=
  tendsto_nhds_unique (heightIntegral A (map_ne θ (SmallField.coordinates_ne_zero ha))
    (X := fun i => (z.eval (a i)).val.rep) (fun i => he (a i))).2.1
    (Global.raw_limit hh (z.eval ∘ a))

include he in
omit [CharZero E] [CharZero X.Fn] in
lemma charge_integral (hD : genericPoint X ∉ D) :
    (∫ v, charge A v e ∂A.G.μ) = secCount z e.a e.b := by
  have test' {U : Type} [Fintype U] {a : U → X.Raw} (ha : X.atGen ∘ a ≠ 0) :=
    logMaxTest A (map_ne θ ha) (X := fun i => (z.eval (a i)).val.rep) (fun i => he (a i))
  have h := countIntegral ((test' (SmallField.coordinates_ne_zero e.gen)).sub
    (test' (equations_ne e hD)))
  exact h.2.limUnder_eq.symm

include hz e in
/-- The degree estimate of §6 in terms of the generic determinant.
The input is any independent system of rational 1-forms, together with
regularity of its wedge in local frames of T. -/
theorem slope (hD : genericPoint X ∉ D) (hw : LinearIndependent X.Fn w)
    (g : LogSection T D w) :
    lineHeight z (SmallField.constants hh π z) T ≤ reduced z D := by
  have := IsProjective.isProper π
  have : Algebra.EssFiniteType ℚ X.Fn := by
    have h := π.essFiniteType_spFn
    rw [Subsingleton.elim π.spFn.toAlgebra (inferInstance : Algebra ℚ X.Fn)] at h
    exact h
  let x := Sum.elim (X.atGen ∘ e.a) (X.atGen ∘ e.b)
  obtain ⟨F,hF,f,hf,t,p,ht,hp⟩ := enlarge (z.evalFn hz) x
  let := f.toAlgebra
  let ψ := (Ultrafield.bddHeight hh).subtype.comp F.val.toRingHom
  have := countableField F
  obtain ⟨L,hj⟩ := measuredLimit Switching.rational
    u H (Rational ι) ψ hh (fun q => Ultrafield.mem_bddHeight.mp q.val.property)
  have he' (s : X.Raw) : Ultrafield.mk (z.eval s).val.rep =
      ψ (algebraMap X.Fn F (X.atGen s)) := by
    rw [Ultrafield.mk_rep,← SmallField.eval_atGen hh z hz]
    exact congrArg Subtype.val (hf (X.atGen s)).symm
  have hm : MarkedEquations L t e := by
    refine pins L (r := p) (X := fun j => (z.evalFn hz (x j)).val.rep) ht ?_ hp
    intro j
    rw [Ultrafield.mk_rep]
    cases j with
    | inl i => exact congrArg Subtype.val (hf (X.atGen (e.a i))).symm
    | inr i => exact congrArg Subtype.val (hf (X.atGen (e.b i))).symm
  obtain ⟨P,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  have h := integral L π e hj hD hm ha hb hw g
  rw [mean_eq L hh z he' hb,mean_eq L hh z he' ha,charge_integral L e hh z he' hD] at h
  rw [lineHeight_eq z (SmallField.constants hh π z) ha hb,reduced_eq z (SmallField.constants hh π z) (by rwa [hz]) e]
  exact h

end Slope

end VojtaGVF.Cotangent
