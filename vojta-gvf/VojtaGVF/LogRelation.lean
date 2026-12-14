module

public import VojtaGVF.TameGerms
import all OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import all OAI.NumberTheory.Vojta.Geometry.LogDifferential.Elimination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith

section LogGerms
open Filter Topology Module
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Tame

variable {ι A : Type} [Field A] {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} (w : ∀ i, FinPlace (F i)) (φ : A →+* Ultrafield u F)

local notation "O" => domain w φ
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "ν" => Ultrafield.mk (u := u) (F := B₀ w)
local notation "T" => Ultrafield u (B₀ w)

local notation "ρ" => reductionMap w φ
local notation "l" => symbol w φ
variable (ht : ∀ᶠ i in u, (w i).e < (w i).resPrime.val)

include ht in
private theorem isLog :
    letI := (ρ).toAlgebra
    Dlog.IsLog (O) (l) := by
  let := (ρ).toAlgebra
  constructor
  · rw [symbol_eq w φ ((map_zero (m)).trans (map_zero φ).symm)]
    apply Ultrafield.mk_eq_zero.mpr
    filter_upwards [ht] with i hi
    rw [Pi.zero_apply,reduce_lift _ hi,(log_symbol _ hi).zero]
  · intro x y hx hy
    have hx' : ∀ᶠ i in u, (φ x).rep i ≠ 0 := Ultrafield.mk_ne_zero.mp
      ((Ultrafield.mk_rep _).trans_ne ((map_ne_zero φ).mpr hx))
    have hy' : ∀ᶠ i in u, (φ y).rep i ≠ 0 := Ultrafield.mk_ne_zero.mp
      ((Ultrafield.mk_rep _).trans_ne ((map_ne_zero φ).mpr hy))
    have he : m ((φ x).rep * (φ y).rep) = φ (x*y) := by simp only [map_mul,Ultrafield.mk_rep]
    rw [symbol_eq _ _ he,symbol,symbol,← map_add]
    apply Ultrafield.mk_eq_mk.mpr
    filter_upwards [ht,hx',hy'] with i hi hx hy
    rw [Pi.mul_apply,Pi.add_apply,reduce_lift _ hi,reduce_lift _ hi,reduce_lift _ hi,
      (log_symbol _ hi).mul hx hy]
  · intro x y
    let X (i) := (reps w φ x i).val
    let Y (i) := (reps w φ y i).val
    have he : m (X + Y) = φ (x+y : O).val := by
      rw [map_add,show m X = _ from reps_spec w φ x,show m Y = _ from reps_spec w φ y,
        ← map_add]; rfl
    change ρ (x+y) * l (x+y : O).val = ρ x * l x.val + ρ y * l y.val
    rw [map_add,symbol_eq w φ he,symbol_eq w φ (reps_spec w φ x),symbol_eq w φ (reps_spec w φ y)]
    change (evalInt w φ x + evalInt w φ y) * _ = evalInt w φ x * _ + evalInt w φ y * _
    simp only [evalInt,← map_add,← map_mul]
    apply Ultrafield.mk_eq_mk.mpr
    filter_upwards [ht] with i hi
    simp only [Pi.mul_apply,Pi.add_apply,reduce_lift _ hi]
    rw [← map_add]
    exact (log_symbol _ hi).add _ _

variable [CharZero A] (hp : Tendsto (fun i => ((w i).resPrime.val : ℝ)) u atTop)

lemma rat_mk (q : ℚ) :
    m (fun i => algebraMap ℚ (F i) q) = φ (algebraMap ℚ A q) := by
  exact DFunLike.congr_fun (Subsingleton.elim ((m).comp (algebraMap ℚ (∀ i, F i)))
    (φ.comp (algebraMap ℚ A))) q

include hp in
lemma rat_mem (q : ℚ) : algebraMap ℚ A q ∈ O := by
  obtain ⟨C,hC⟩ := Descent.rational_bound q
  apply (domain_iff w φ (rat_mk φ q)).mpr
  filter_upwards [hp.eventually (eventually_gt_atTop C)] with i hi
  rw [← FinPlace.abv_comap]
  refine Descent.integral_of_bound (r := 1) (finrank_self ℚ).le ?_ (hC (Descent.prime (w i)).place)
  rwa [pow_one,FinPlace.resPrime_comap]

include hp ht in
lemma log_rat (q : ℚ) : l (algebraMap ℚ A q) = 0 := by
  by_cases hq : q = 0
  · rw [hq,map_zero]
    let := (ρ).toAlgebra
    exact (isLog w φ ht).zero
  have hi := (domain_iff w φ (rat_mk φ q)).mp (rat_mem w φ hp q)
  have hi' := (domain_iff w φ (rat_mk φ q⁻¹)).mp (rat_mem w φ hp _)
  rw [symbol_eq w φ (rat_mk _ q)]
  apply Ultrafield.mk_eq_zero.mpr
  filter_upwards [ht,hi,hi'] with i h h₁ h₂
  rw [map_inv₀,map_inv₀,inv_le_one₀ ((w i).abv.pos ((map_ne_zero _).mpr hq))] at h₂
  have e : (Descent.prime (w i)).abv q = 1 := by
    rw [Descent.prime,FinPlace.abv_comap]
    exact le_antisymm h₁ h₂
  rw [reduce_lift _ h,rational,MovingLine.order,dite_eq_left
    (ArithmeticJacobian.step_fin_pos _)]
  exact (congrArg (Int.cast : ℤ → ModP (w i)) (Descent.ord_unit e)).trans Int.cast_zero

include ht hp in
/-- A logarithmic relation over a characteristic zero valuation ring
can be tested in a ring of germs modulo p, even with nilpotents. -/
theorem eliminate [IsAlgClosed A] {I : Type} [Fintype I] (a : I → O) (x : I → A) (y : A)
    (he : ∑ i, a i • dlog ℚ (x i) = dlog ℚ y) :
    ∑ i, ρ (a i) * l (x i) = l y := by
  let := (ρ).toAlgebra
  let z (x : A) := (dlog ℚ x,l x)
  have h₁ := Dlog.dlog_isLog ℚ (O)
  have h₂ := isLog w φ ht
  have hz : Dlog.IsLog (O) z :=
    ⟨Prod.ext h₁.zero h₂.zero,fun hx hy => Prod.ext (h₁.mul hx hy) (h₂.mul hx hy),
      fun a b => Prod.ext (h₁.add a b) (h₂.add a b)⟩
  let d := (∑ i, a i • z (x i)) - z y
  have hm : d ∈ Submodule.span (O) (Set.range z) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))) (Submodule.subset_span (Set.mem_range_self _))
  have hr := hz.eliminate (E := ℚ) (Dlog.val_nat _ (rat_mem w φ hp)) (LinearMap.fst (O) _ _)
    (fun _ => rfl) d hm (by
      change d.1 ∈ _
      simp only [d,Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,z,he,sub_self,Submodule.zero_mem])
  have hd : d ∈ (LinearMap.snd (O) _ _).ker := by
    refine Submodule.span_le.mpr ?_ hr
    rintro _ ⟨q,rfl⟩
    exact log_rat w φ ht hp q
  have e : d.2 = 0 := hd
  unfold d at e
  rw [Prod.snd_sub,Prod.snd_sum,sub_eq_zero] at e
  exact e

end VojtaGVF.Tame

end LogGerms

section EvaluateModP
open Filter Topology Module
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Tame

variable {ι A : Type} [Field A] {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} (w : ∀ i, FinPlace (F i)) (φ : A →+* Ultrafield u F)

local notation "O" => domain w φ
local notation "m" => Ultrafield.mk (u := u) (F := F)
local notation "ν" => Ultrafield.mk (u := u) (F := B₀ w)
local notation "T" => Ultrafield u (B₀ w)

local notation "ρ" => reductionMap w φ
local notation "l" => symbol w φ
variable (ht : ∀ᶠ i in u, (w i).e < (w i).resPrime.val)

variable [CharZero A] [IsAlgClosed A] {I : Type} [Fintype I]
  (hp : Tendsto (fun i => ((w i).resPrime.val : ℝ)) u atTop)

include hp ht in
theorem evaluate {a x : I → A} {y : A}
    {Z X : I → ∀ i, F i} {Y : ∀ i, F i}
    (ha : ∀ j, m (Z j) = φ (a j)) (hx : ∀ j, m (X j) = φ (x j)) (hy : m Y = φ y)
    (hi : ∀ᶠ i in u, ∀ j, (w i).abv (Z j i) ≤ 1)
    (he : ∑ j, a j • dlog ℚ (x j) = dlog ℚ y) :
    ∀ᶠ i in u, (w i).abv (∑ j, Z j i * value (w i) (X j i) - value (w i) (Y i)) ≤
      (w i).abv (w i).resPrime.val := by
  let a' (j) : O := ⟨a j,(domain_iff w φ (ha j)).mpr (hi.mono fun _ h => h j)⟩
  have hr := eliminate w φ ht hp a' x y he
  have e (j) : ρ (a' j) = ν (fun i => reduce (w i) (reps w φ (a' j) i)) := rfl
  simp only [e,symbol_eq _ _ hy,fun j => symbol_eq w φ (hx j),← map_mul,← map_sum] at hr
  filter_upwards [Ultrafield.mk_eq_mk.mp hr,
    eventually_all.mpr fun j => reps_eq w φ (x := a' j) (ha j)] with i h hZ
  have he' : reduce (w i) (∑ j, reps w φ (a' j) i * lift (w i) (X j i)) =
      reduce (w i) (lift (w i) (Y i)) := by
    simp only [map_sum,map_mul]
    simpa only [Finset.sum_apply,Pi.mul_apply] using h
  have hs := (mod_eq _ _ _).mp he'
  simpa only [value,show ∀ z : O₀ w i, z.val = (integers (w i)).subtype z from fun _ => rfl,
    map_sum,map_mul,show ∀ j, (integers (w i)).subtype (reps w φ (a' j) i) = Z j i from hZ]
    using hs

end VojtaGVF.Tame

end EvaluateModP

section ModPChange
open Filter Topology Module IsLocalRing
namespace VojtaGVF.Tame
open Descent

variable {K L I : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype I]
  (w : FinPlace K)
local notation "P" => w.abv (w.resPrime.val : K)

lemma adjust {a x x' : I → K} {y y' : K} (ha : ∀ i, w.abv (a i) ≤ 1)
    (h : w.abv (∑ i, a i * x i - y) ≤ P)
    (hx : ∀ i, w.abv (x i - x' i) ≤ P) (hy : w.abv (y - y') ≤ P) :
    w.abv (∑ i, a i * x' i - y') ≤ P := by
  have h₁ := (w.isNonarchimedean _ _).trans (max_le h hy)
  have h₂ : w.abv (∑ i, a i * (x i - x' i)) ≤ P := by
    apply sum_le w _ (w.abv.nonneg _)
    intro i
    rw [map_mul]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (ha i)).trans (hx i)
  have h₃ := (w.isNonarchimedean _ (-(∑ i, a i * (x i - x' i)))).trans
    (max_le h₁ ((w.abv.map_neg _).le.trans h₂))
  simp only [mul_sub,Finset.sum_sub_distrib,← sub_eq_add_neg] at h₃
  rwa [sub_add_sub_cancel,sub_sub_sub_cancel_left] at h₃

/-- Descent of an integral congruence to the original field. -/
lemma descend {j : K →+* L} {v : FinPlace L} (hv : v.comap j = w)
    (hw : w.e < w.resPrime.val) (ht : v.e < v.resPrime.val)
    {a x : I → K} {y : K} (ha : ∀ i, w.abv (a i) ≤ 1)
    (h : v.abv (∑ i, j (a i) * value v (j (x i)) - value v (j y)) ≤ v.abv v.resPrime.val) :
    w.abv (∑ i, a i * value w (x i) - value w y) ≤ P := by
  have ha' (i) : v.abv (j (a i)) ≤ 1 := by rw [← FinPlace.abv_comap,hv]; exact ha i
  have he := adjust v ha' h (fun i => compatible v j ht hv hw (x i)) (compatible v j ht hv hw y)
  have hp : v.resPrime = w.resPrime := by rw [← FinPlace.resPrime_comap j,hv]
  rw [← hv,FinPlace.abv_comap,FinPlace.abv_comap,map_sub,map_sum]
  simp only [map_mul,map_natCast,hv,← hp]
  exact he

end VojtaGVF.Tame

end ModPChange

section LogRelation
open Filter Topology Module IntermediateField
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Tame

open Descent KaehlerDifferential

variable {ι : Type} {F : ι → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
  {u : Ultrafilter ι} {b : ℕ} (hd : ∀ i, finrank ℚ (F i) ≤ b)
  (w : ∀ n, FinPlace (F n)) (hp : Tendsto (fun i => ((w i).resPrime.val : ℝ)) u atTop)

local notation "U" => Ultrafield u F
local notation "m" => Ultrafield.mk (u := u) (F := F)

variable {I E : Type} [Fintype I] [Field E] [CharZero E] {φ : E →+* Ultrafield u F}

include hd hp in
/-- Relations of logarithmic differentials specialize modulo (p), including
all ramification layers. The ambient field E need not be algebraically closed. -/
theorem relation {a x : I → E} {y : E} {Z X : I → ∀ i, F i} {Y : ∀ i, F i}
    (ha : ∀ k, m (Z k) = φ (a k)) (hx : ∀ k, m (X k) = φ (x k)) (hy : m Y = φ y)
    (hi : ∀ᶠ i in u, ∀ k, (w i).abv (Z k i) ≤ 1)
    (he : ∑ k, a k • dlog ℚ (x k) = dlog ℚ y) :
    ∀ᶠ i in u, (w i).abv (∑ k, Z k i * value (w i) (X k i) - value (w i) (Y i)) ≤
      (w i).abv (w i).resPrime.val := by
  let A := AlgebraicClosure U
  obtain ⟨L,_,_,j,v,g,hv,ht,hg⟩ := refine_fields hd w hp A
  let f := (algebraMap U A).comp φ
  let := f.toAlgebra
  have hrel : ∑ k, f (a k) • dlog ℚ (f (x k)) = dlog ℚ (f y) := by
    have e := congrArg (KaehlerDifferential.map ℚ ℚ E A) he
    rw [map_sum] at e
    refine Eq.trans ?_ (e.trans (map_dlog _ _ y))
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,map_dlog,← IsScalarTower.algebraMap_smul A]
    rfl
  have hrep {z : E} {D : ∀ i, F i} (h : m D = φ z) :
      Ultrafield.mk (fun t => j t (D t.2)) = g (f z) := by
    rw [← hg,h]; rfl
  have heq (z) : (v z).resPrime = (w z.2).resPrime := by rw [← hv z,FinPlace.resPrime_comap]
  have hp' : Tendsto (fun z => ((v z).resPrime.val : ℝ)) (flags A u) atTop := by
    simp_rw [heq]
    exact hp.comp projects
  have hi' : ∀ᶠ z in flags A u, ∀ k, (v z).abv (j z (Z k z.2)) ≤ 1 := by
    filter_upwards [(projects (A := A)).eventually hi] with z hz k
    rw [← FinPlace.abv_comap,hv]
    exact hz k
  have H := evaluate v g ht hp'
    (fun k => hrep (ha k)) (fun k => hrep (hx k)) (hrep hy) hi' hrel
  by_contra h
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at h
  obtain ⟨z,hh,hs,hZ,ht',hg'⟩ := ((projects (A := A)).eventually h |>.and
    (projects.eventually hi |>.and ((projects.eventually
      (hp.eventually (eventually_gt_atTop (b : ℝ)))).and (ht.and H)))).exists
  have hw := (e_le_degree (w z.2)).trans_lt ((hd z.2).trans_lt
    (show b < (w z.2).resPrime.val from by exact_mod_cast hZ))
  exact hh (descend _ (x := fun k => X k z.2) (y := Y z.2) (hv z) hw ht' hs hg')

end VojtaGVF.Tame

end LogRelation

section UniformRelation
open Filter Topology Module KaehlerDifferential
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Descent

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {r : ℕ} (hd : ∀ n, finrank ℚ (F n) ≤ r)

abbrev Fins (F : ι → Type) [∀ i, Field (F i)] := Σ i, FinPlace (F i)

/-- Compactness with two quantifiers: one fixed bound for the excluded
primes and one large set of indices. -/
lemma large_primes (P : ∀ n, FinPlace (F n) → Prop)
    (h : ∀ v : Ultrafilter (Fins F), Tendsto (fun z : Fins F => z.1) v u →
      Tendsto (fun z : Fins F => (z.2.resPrime.val : ℝ)) v atTop → ∀ᶠ z : Fins F in v, P z.1 z.2) :
    ∃ c : ℝ, ∀ᶠ n in u, ∀ w : FinPlace (F n), c < (w.resPrime.val : ℝ) → P n w := by
  let f := fun z : Fins F => (z.2.resPrime.val : ℝ)
  let l := comap (fun z : Fins F => z.1) (u : Filter ι) ⊓ comap f atTop
  have he : ∀ᶠ z in l, P z.1 z.2 := by
    obtain ⟨_,he⟩ := finite_cover l (fun _ : Unit => fun z => P z.1 z.2) fun v hv =>
      ⟨(),h v (tendsto_iff_comap.mpr (hv.trans inf_le_left))
        (tendsto_iff_comap.mpr (hv.trans inf_le_right))⟩
    exact he.mono fun _ hx => hx.choose_spec.2
  obtain ⟨a,ha,b,hb,e⟩ := mem_inf_iff.mp he
  obtain ⟨s,hs,gs⟩ := mem_comap.mp ha
  obtain ⟨t,ht,gt⟩ := mem_comap.mp hb
  obtain ⟨c,hc⟩ := eventually_atTop.mp (eventually_mem_set.mpr ht)
  refine ⟨c,?_⟩
  filter_upwards [hs] with n hn w hw
  exact (show (⟨n,w⟩ : Fins F) ∈ {z | P z.1 z.2} by
    rw [e]
    exact ⟨gs hn,gt (hc _ hw.le)⟩)

variable {I E : Type} [Fintype I] [Field E] [CharZero E] {φ : E →+* Ultrafield u F}

include hd in
theorem uniform_relation {a x : I → E} {y : E}
    {A X : I → ∀ n, F n} {Y : ∀ n, F n}
    (ha : ∀ i, Ultrafield.mk (A i) = φ (a i)) (hx : ∀ i, Ultrafield.mk (X i) = φ (x i))
    (hy : Ultrafield.mk Y = φ y)
    (he : ∑ i, a i • dlog ℚ (x i) = dlog ℚ y) :
    ∃ c : ℝ, ∀ᶠ n in u, ∀ w : FinPlace (F n), c < (w.resPrime.val : ℝ) →
      (∀ i, w.abv (A i n) ≤ 1) →
        w.abv (∑ i, A i n * Tame.value w (X i n) - Tame.value w (Y n)) ≤ w.abv w.resPrime.val := by
  refine large_primes _ fun v hv hp => ?_
  by_cases hi : ∀ᶠ z : Fins F in v, ∀ i, z.2.abv (A i z.1) ≤ 1
  · let G := fun z : Fins F => F z.1
    let f := focus hv φ
    have lift {e : E} {T : ∀ i, F i} (ht : Ultrafield.mk T = φ e) :
        Ultrafield.mk (fun z : Fins F => T z.1) = f e := by
      rw [show f e = Ultrafield.reindex _ hv (φ e) from rfl,← ht,Ultrafield.reindex_mk]
    have h := Tame.relation (F := G) (u := v) (fun z => hd z.1) (fun z => z.2)
      hp (fun i => lift (ha i)) (fun i => lift (hx i)) (lift hy) hi he
    exact h.mono fun _ hh _ => hh
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at hi
  exact hi.mono fun _ hn h => (hn h).elim

end VojtaGVF.Descent

end UniformRelation
