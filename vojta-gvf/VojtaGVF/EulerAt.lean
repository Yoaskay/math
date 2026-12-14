module

public import VojtaGVF.Tangent
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module KaehlerDifferential CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

section GoodFrame
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

def Good (R : ReductionModel π) (D : Set X) (t : Fin n → (boundaryLog D).Raw)
    (x : X.pt F) (w : FinPlace F) : Prop :=
  (∀ j, w.abv (x.eval (raw (t j))) ≤ 1) ∧
    (R.contact D x w ↔ ∃ j, w.abv (x.eval (raw (t j))) < 1)

variable {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  {x : ∀ i, X.pt (E i)} {w : ∀ i, Place (E i)}

lemma near_good (R : ReductionModel π) (snc : SNC π D)
    (hc : IsCenter u x w z) (ht : ChartAt π D t z) :
    ∃ C : PlaceBound, 0 ≤ C ∧ ∀ᶠ i in u, C (w i).base = 0 →
      ∀ p : FinPlace (E i), w i = .fin p → Good R D t (x i) p := by
  rcases ArithmeticJacobian.Bridge.move_or_fix u (fun i => (w i).base) with hm|⟨b,hb⟩
  · have H j := Model.units_at_center hc hm (s := raw (t j))
      (X.regAt_𝒪.mp (PrelogSh.raw_regAt (ht.reg j)))
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [eventually_all.mpr H,countSpec.center R snc.isClosed hc hm] with i hi h _ p e
    rw [e,Place.abv_fin] at hi
    exact ⟨fun j => (hi j).1, (h p e).trans ((ht.chart.mem_iff snc.isClosed).trans
      (exists_congr fun j => (hi j).2.symm))⟩
  · refine ⟨Finsupp.single b 1,Finsupp.single_nonneg.mpr zero_le_one,?_⟩
    filter_upwards [hb] with i hi he
    rw [hi,Finsupp.single_eq_same] at he
    exact (one_ne_zero he).elim

end GoodFrame

section MetricComparison
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

/-- A frame with both operator bounds at a point and a place. -/
def Compares (R : ReductionModel π) (D : Set X) (a : J → X.Raw)
    (s : I → (logCotangent π D).Raw) (U : Cover π D n)
    (x : X.pt F) (v : Place F) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ i, ChartAt π D (U.m i) x.support ∧
    (C = 0 → ∀ w, v = .fin w → Good R D (U.m i) x w) ∧ ∀ l : Tangent π D x,
    norm a s x v l ≤ Real.exp C * size (frame π D (U.m i)) x v l ∧
    size (frame π D (U.m i)) x v l ≤ Real.exp C * norm a s x v l

omit [NumberField K] in
lemma norm_nonneg (x : X.pt F) (v : Place F) (l : Tangent π D x) :
    0 ≤ norm a s x v l :=
  div_nonneg (peak_nonneg ..) (peak_nonneg ..)

variable (R : ReductionModel π)

lemma compares_mono (U : Cover π D n) (x : X.pt F) (v : Place F) :
    Monotone (Compares R D a s U x v) := by
  rintro C C' h ⟨hC,i,hi,hg,he⟩
  exact ⟨hC.trans h,i,hi,fun hz => hg (le_antisymm (h.trans_eq hz) hC),fun l => ⟨(he l).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr h) (peak_nonneg ..)),(he l).2.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg x v l))⟩⟩

/-- Both bounds are uniform in the point and *all* number fields. The
exceptional log-constant has finite support on the rational places. -/
theorem norm_comparison [IsProper π] (snc : SNC π D)
    (ha : P.Generates a) (hs : System (logCotangent π D) P s) (U : Cover π D n) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (v : Place F),
      Compares R D a s U x v (C v.base) := by
  apply heightSpec.uniform π (fun x v => Compares R D a s U x v)
    (fun x v => compares_mono R U x v)
  intro ι u E _ _ x w y hc
  obtain ⟨i,hi⟩ := U.cover y
  let t := frame π D (U.m i)
  have ht (p) : (logCotangent π D).TwRegAt P y (twisted a t p) :=
    (ha.reg p.1 y).smul_twist (M := logCotangent π D) (regAt_dlog π D (hi.reg p.2))
  obtain ⟨B,hB⟩ := near_size hc ht (fun j => hs.reg j y) (frame_span ha snc hi)
  obtain ⟨C,hC⟩ := near_size hc (fun j => hs.reg j y) ht (hs.generate y)
  obtain ⟨A,hA,hg⟩ := near_good R snc hc hi
  let E' := B ⊔ C ⊔ A
  have low : A ≤ E' := le_sup_right
  have lb : B ≤ E' := le_sup_left.trans le_sup_left
  have lc : C ≤ E' := le_sup_right.trans le_sup_left
  refine ⟨E',?_⟩
  filter_upwards [hc.support.eventually (hi.near snc),hB,hC,hg] with j hj hb hc hg
  refine ⟨(hA.trans low) _,i,hj,fun h => hg (le_antisymm ((low _).trans_eq h) (hA _)),fun l => ?_⟩
  have hp := peak_pos ha (x j) (w j)
  have hf := hb l
  have hg := hc l
  rw [size_twisted,← mul_assoc,mul_right_comm] at hf
  rw [size_twisted,mul_comm] at hg
  unfold norm
  constructor
  · apply (div_le_iff₀ hp).mpr
    exact hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (lb _)) (peak_nonneg ..)) hp.le)
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    exact hg.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (lc _)) (peak_nonneg ..))

/-- Off the exceptional set the unit ball is exactly the integral lattice
in one of the logarithmic frames. -/
lemma compares_zero (U : Cover π D n) (x : X.pt F) (w : FinPlace F)
    (h : Compares R D a s U x (.fin w) 0) :
    ∃ i, ChartAt π D (U.m i) x.support ∧ Good R D (U.m i) x w ∧ ∀ l : Tangent π D x,
      norm a s x (.fin w) l = size (frame π D (U.m i)) x (.fin w) l := by
  obtain ⟨_,i,hi,hg,he⟩ := h
  simp only [Real.exp_zero,one_mul] at he
  exact ⟨i,hi,hg rfl w rfl,fun l => (he l).1.antisymm (he l).2⟩

end MetricComparison

section EulerVector
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

open scoped Matrix

def Isometric (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (x : X.pt F) (w : FinPlace F) (t : Fin n → (boundaryLog D).Raw) : Prop :=
  ∀ l : Tangent π D x, norm a s x (.fin w) l = size (frame π D t) x (.fin w) l

def IntegralTest (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (x : X.pt F) (w : FinPlace F) (m : (boundaryLog D).Raw) : Prop :=
  ∀ l : Tangent π D x, norm a s x (.fin w) l ≤ 1 →
    w.abv (l (test π D m x.support)) ≤ 1

/-- The intrinsic congruence on all integral logarithmic coordinates
in the fixed cover, including those from other frames. -/
def IsEuler (a : J → X.Raw) (s : I → (logCotangent π D).Raw) (U : Cover π D n)
    (x : X.pt F) (w : FinPlace F) (θ : Tangent π D x) : Prop :=
  ∀ i j, IntegralTest a s x w (U.m i j) →
    w.abv (θ (test π D (U.m i j) x.support) - Tame.value w (x.eval (raw (U.m i j)))) ≤
      w.abv w.resPrime.val

variable {x : X.pt F} {w : FinPlace F}

omit [NumberField K] in
lemma Isometric.integral (h : Isometric a s x w t) (j : Fin n) :
    IntegralTest a s x w (t j) := by
  intro l hl
  rw [h] at hl
  exact (le_peak (.fin w) (fun k => l (frame π D t k x.support)) j).trans hl

omit [NumberField K] in
lemma Isometric.bound (h : Isometric a s x w t)
    (b : Basis (Fin n) (X.Os x.support) (logCotangent π D x.support))
    (hb : ∀ i, b i = test π D (t i) x.support) {m : (boundaryLog D).Raw}
    (hm : IntegralTest a s x w m) {c : Fin n → F}
    (hc : ∀ v, (coordinates x.evalOs b).symm v (test π D m x.support) = c ⬝ᵥ v) :
    ∀ j, w.abv (c j) ≤ 1 := by
  intro j
  let v : Fin n → F := Pi.single j 1
  have h' : norm a s x (.fin w) ((coordinates x.evalOs b).symm v) ≤ 1 := by
    rw [h]
    refine peak_le zero_le_one fun k => ?_
    rw [frame,← hb,coordinates_symm,Place.abv_fin]
    simp [v,Pi.single_apply,apply_ite w.abv]
    split <;> simp
  have he := hm _ h'
  rwa [hc,show c ⬝ᵥ v = c j by simp [v]] at he

omit [NumberField K] in
/-- Uniqueness as a class modulo p, not only modulo the maximal ideal. -/
lemma IsEuler.unique (U : Cover π D n) {θ ψ : Tangent π D x}
    (h : IsEuler a s U x w θ) (h' : IsEuler a s U x w ψ)
    {i : U.A} (hi : Isometric a s x w (U.m i)) :
    norm a s x (.fin w) (θ - ψ) ≤ w.abv w.resPrime.val := by
  rw [hi]
  refine peak_le (w.abv.nonneg _) fun j => ?_
  have h₁ := h i j (hi.integral j)
  have h₂ := h' i j (hi.integral j)
  rw [← map_neg_eq_map] at h₂
  have e := (w.isNonarchimedean _ _).trans (max_le h₁ h₂)
  rw [← sub_eq_add_neg,sub_sub_sub_cancel_right] at e
  exact e

end EulerVector

section EulerChange
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

open scoped Matrix

open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
local notation "η" => genericPoint X

variable {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  {x : ∀ i, X.pt (E i)} {r : ℕ}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
  (hd : ∀ i, finrank ℚ (E i) ≤ r) (snc : SNC π D)

omit [NumberField K] in
lemma Cover.at_generic (U : Cover π D n) (snc : SNC π D) (i : U.A) :
    ChartAt π D (U.m i) (genericPoint X) := by
  obtain ⟨y,hy⟩ := U.valid i
  exact LogFibre.at_generic (hy.near snc)

omit [∀ i, NumberField (E i)] in
include hx in
lemma log_rep {m : (boundaryLog D).Raw} (hm : (boundaryLog D).RegAt η m) :
    Ultrafield.mk (fun i => (x i).eval (raw m)) = Model.genericMap hx (X.atGen (raw m)) := by
  refine (Ultrafield.mk_eq_mk (y := eval x (X.atGen (raw m)))).mpr ?_
  exact (eval_eq hx (X.regAt_𝒪.mp (PrelogSh.raw_regAt hm)) (f := X.atGen (raw m)) rfl).mono
    (fun _ h => h.symm)

/-- Transport an Euler vector, given by exact local lifts in a frame,
to a second integral differential. -/
def Transition (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (q : X.pt F) (w : FinPlace F) (t : Fin n → (boundaryLog D).Raw)
    (m : (boundaryLog D).Raw) : Prop :=
  Isometric a s q w t → IntegralTest a s q w m →
    ∀ θ : Tangent π D q, (∀ i, θ (test π D (t i) q.support) = Tame.value w (q.eval (raw (t i)))) →
      w.abv (θ (test π D m q.support) - Tame.value w (q.eval (raw m))) ≤ w.abv w.resPrime.val

include hx hd snc in
lemma change (ht : ChartAt π D t η) {m : (boundaryLog D).Raw}
    (hm : (boundaryLog D).RegAt η m) (hn : X.atGen (raw m) ≠ 0) :
    ∃ c : ℝ, ∀ᶠ i in u, ∀ w : FinPlace (E i), c < (w.resPrime.val : ℝ) →
      Transition a s (x i) w t m := by
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨b,hb,h⟩ := frame_formula snc (fun _ : Unit => m) (fun _ => hm) (fun _ => hn)
    (l := t) ht.reg ht.chart
  let y := X.atGen (raw m)
  let δ := OAI.NumberTheory.Vojta.Geometry.dlog ℚ y
  let c (i) := b.coord i δ
  have he : ∑ j, c j • OAI.NumberTheory.Vojta.Geometry.dlog ℚ (X.atGen (raw (t j))) = δ := by
    simp_rw [← hb]
    exact b.sum_repr δ
  have hc (i) : Ultrafield.mk (eval x (c i)) = Model.genericMap hx (c i) := rfl
  obtain ⟨C,hC⟩ := Descent.uniform_relation hd hc
    (fun j => log_rep hx (m := t j) (ht.reg j)) (log_rep hx hm) he
  refine ⟨C,?_⟩
  filter_upwards [hC,hx.eventually (ht.near snc),hx.eventually (h ())] with i hi hu h' w hw
  intro hmetric htest θ hθ
  obtain ⟨d,hd⟩ := hu.basis snc
  have hh : test π D m (x i).support = ∑ j, genRepr (c j) (x i).support • d j := by
    simp_rw [hd]
    exact h'
  have hcoef := hmetric.bound d hd htest (c := fun j => eval x (c j) i) (fun v =>
    evaluate (M := logCotangent π D) _ (s := test π D m) (a := genRepr ∘ c) d hh v)
  rw [hh,map_sum]
  simp_rw [LinearMap.map_smulₛₗ,hd,hθ]
  exact hi w hw hcoef

include hx hd snc in
theorem transitions (U : Cover π D n) :
    ∃ N : ℕ, ∀ᶠ i in u, ∀ w : FinPlace (E i), N < w.resPrime.val →
      ∀ j k l, Transition a s (x i) w (U.m j) (U.m k l) := by
  choose C hC using fun p : U.A × U.A × Fin n =>
    change (a := a) (s := s) hx hd snc (U.at_generic snc p.1)
      ((U.at_generic snc p.2.1).reg p.2.2) (((U.at_generic snc p.2.1).generic snc p.2.2).2)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine ⟨N,?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi w hw j k l
  exact hi (j,k,l) w ((hB (Set.mem_range_self (j,k,l))).trans_lt
    (hN.trans (by exact_mod_cast hw)))

end EulerChange

section EulerAt
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {z : X} {n : ℕ}

open logCotangent
open OAI.NumberTheory.Transcendence.Arith

variable {A : Type} {t : Fin n → (boundaryLog D).Raw}

variable {M : ModSh X.𝒪} {P : X.Line} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F] [NumberField F]

variable {a : J → X.Raw} {s : I → (logCotangent π D).Raw}

open scoped Matrix

variable {x : X.pt F} {R : ReductionModel π} {w : FinPlace F}
  {U : Cover π D n} {θ : Tangent π D x}
open Descent (prime clear)

/-- In a good frame this representative has the exact chosen lifts as
coordinates. Its class on all integral tests is independent of choices. -/
def EulerLift (R : ReductionModel π) (D : Set X)
    (a : J → X.Raw) (s : I → (logCotangent π D).Raw) (U : Cover π D n)
    (x : X.pt F) (w : FinPlace F) (θ : Tangent π D x) : Prop :=
  IsEuler a s U x w θ ∧ norm a s x (.fin w) θ ≤ 1 ∧
    ∃ i, ChartAt π D (U.m i) x.support ∧ Good R D (U.m i) x w ∧
      Isometric a s x w (U.m i) ∧
      ∀ j, θ (test π D (U.m i j) x.support) = Tame.value w (x.eval (raw (U.m i j)))

lemma euler_at (snc : SNC π D) (hc : Compares R D a s U x (.fin w) 0)
    (h : ∀ i j k, Transition a s x w (U.m i) (U.m j k)) :
    ∃ θ, EulerLift R D a s U x w θ := by
  obtain ⟨i,hi,hg,he⟩ := compares_zero R U x w hc
  obtain ⟨b,hb⟩ := hi.basis snc
  let θ := (coordinates x.evalOs b).symm (fun j => Tame.value w (x.eval (raw (U.m i j))))
  have eq (j) : θ (test π D (U.m i j) x.support) = Tame.value w (x.eval (raw (U.m i j))) := by
    rw [← hb]
    exact coordinates_symm ..
  refine ⟨θ,fun j k hk => h i j k he hk θ eq,?_,i,hi,hg,he,eq⟩
  rw [he]
  refine peak_le zero_le_one fun j => ?_
  rw [frame,eq,Place.abv_fin]
  exact Tame.integral ..

/-- At the residue field level the vector has the prescribed contact
orders divided by e. In particular a unit gives zero modulo m. -/
lemma EulerLift.reduction (h : EulerLift R D a s U x w θ) (hw : w.e < w.resPrime.val)
    {i : U.A} {j : Fin n} (hij : IntegralTest a s x w (U.m i j)) :
    w.abv ((w.e : F) * θ (test π D (U.m i j) x.support) -
      (Descent.ord w (x.eval (raw (U.m i j))) : F)) < 1 := by
  have ht := (h.1 i j hij).trans_lt w.abv_resPrime_lt_one
  have hu := Tame.reduction w hw (x.eval (raw (U.m i j)))
  have hv : w.abv ((w.e : F) * (θ (test π D (U.m i j) x.support) -
      Tame.value w (x.eval (raw (U.m i j))))) < 1 := by
    rwa [map_mul,Descent.e_unit w hw,one_mul]
  have e := (w.isNonarchimedean _ _).trans_lt (max_lt hv hu)
  rwa [mul_sub,sub_add_sub_cancel] at e

/-- The scalar lives in the prime field and only depends on the rational
prime, even at nontrivial ramification index. -/
def residue (d : ℕ) (c : FinPlace ℚ → ℤ) (p : Nat.Primes) : ZMod p.val :=
  ((↑d * (Function.extend FinPlace.resPrime c 0 p) : ℤ) : ZMod p.val)

lemma residue_le (w : FinPlace F) (d : ℕ) (c : FinPlace ℚ → ℤ) {y t : F}
    (ht : w.abv t ≤ 1)
    (h : w.abv (y - ((↑d * c (prime w) : ℤ) : F) * t) ≤ w.abv w.resPrime.val) :
    w.abv (y - ((residue d c w.resPrime).val : F) * t) ≤ w.abv w.resPrime.val := by
  let p := w.resPrime.val
  let u := (↑d * c (prime w) : ℤ)
  let v := (residue d c w.resPrime).val
  have hu : (u : ZMod p) = residue d c w.resPrime := by
    have he : Function.extend FinPlace.resPrime c 0 w.resPrime = c (prime w) := by
      rw [← Descent.prime_eq w,FinPlace.rat_resPrime_injective.extend_apply]
    rw [residue,he]
  have : NeZero p := ⟨w.resPrime.property.ne_zero⟩
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - v) p).mp (by
    rw [Int.cast_sub,Int.cast_natCast,hu]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm)
  have hi : w.abv (b : F) ≤ 1 :=
    w.isNonarchimedean.apply_intCast_le_one (map_zero_le _ _) (map_one _) (map_neg_eq_map _)
  have hc : w.abv (((u : F) - v) * t) ≤ w.abv (p : F) := by
    rw [← Int.cast_natCast,← Int.cast_sub,hb,Int.cast_mul,Int.cast_natCast,map_mul,map_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (w.abv.nonneg _) (w.abv.nonneg _)) ht).trans
      (mul_le_of_le_one_right (w.abv.nonneg _) hi)
  have he := (w.isNonarchimedean _ _).trans (max_le h hc)
  change w.abv (y - (u : F) * t + ((u : F) - v) * t) ≤ _ at he
  rwa [sub_mul,sub_add_sub_cancel] at he

end EulerAt

end VojtaGVF.LogFibre
