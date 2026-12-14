module

public import VojtaGVF.Global
public import VojtaGVF.Transfer
public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace VojtaGVF.Specialization

section Specialization
open Filter MvPolynomial OAI.NumberTheory.Vojta.Geometry
variable {ι R : Type} {F : ι → Type} [CommRing R] [∀ i, CommRing (F i)] {u : Ultrafilter ι}

/-- A single family of ring maps on a large set realizes each individual
element of a finite type ℤ-algebra. No simultaneous injectivity is needed. -/
theorem spread [Algebra.FiniteType ℤ R] (g : R →+* Ultrafield u F) :
    ∃ U ∈ u, ∃ e : ∀ i ∈ U, R →+* F i, ∀ x : R,
      ∀ᶠ i in u, ∀ hi : i ∈ U, e i hi x = (g x).rep i := by
  classical
  obtain ⟨n,a,ha⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := R)).mp
    inferInstance
  let f := a.toRingHom
  let w := fun j => (g (f (X j))).rep
  let v := eval₂Hom (Int.castRingHom (∀ i, F i)) w
  have hv : Ultrafield.mk.comp v = g.comp f := by
    apply ringHom_ext' (RingHom.ext_int _ _)
    intro i
    simp only [v,w,RingHom.comp_apply,eval₂Hom_X',Ultrafield.mk_rep]
  have he (p) : Ultrafield.mk (v p) = g (f p) := DFunLike.congr_fun hv p
  let b i := (Pi.evalRingHom F i).comp v
  let U := {i | RingHom.ker f ≤ RingHom.ker (b i)}
  have hu : U ∈ u := by
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian (RingHom.ker f)
    have hall : ∀ᶠ i in u, ∀ p : s, b i p = 0 := by
      refine eventually_all.mpr fun p => Ultrafield.mk_eq_zero.mp ?_
      change Ultrafield.mk (u := u) (v p) = 0
      have hp : p.val ∈ RingHom.ker f := by rw [← hs]; exact Submodule.subset_span p.property
      rw [he,RingHom.mem_ker.mp hp,map_zero]
    refine hall.mono fun i hi => ?_
    rw [← hs]
    exact Ideal.span_le.mpr fun p hp => hi ⟨p,hp⟩
  refine ⟨U,hu,fun i hi => RingHom.liftOfSurjective f ha ⟨b i,hi⟩,?_⟩
  intro x
  obtain ⟨p,hp⟩ := (show Function.Surjective f from ha) x
  subst x
  filter_upwards [Ultrafield.mk_eq_iff.mp (he p)] with i hi hu'
  rw [RingHom.liftOfSurjective_comp_apply]
  exact hi

/-- Simultaneous prescribed representatives, including any specified units
and inverses. Every relation in R holds under the resulting map. -/
theorem prescribe [Algebra.FiniteType ℤ R] (g : R →+* Ultrafield u F)
    {A : Type} [Finite A] (x : A → R) (y : A → ∀ i, F i)
    (hy : ∀ a, Ultrafield.mk (y a) = g (x a)) :
    ∀ᶠ i in u, ∃ f : R →+* F i, ∀ a, f (x a) = y a i := by
  obtain ⟨U,hU,f,hf⟩ := spread g
  filter_upwards [hU,eventually_all.mpr (fun a => hf (x a)),
    eventually_all.mpr (fun a => Ultrafield.mk_eq_iff.mp (hy a))] with i hi h h'
  exact ⟨f i hi,fun a => (h a hi).trans (h' a).symm⟩

end Specialization

section Denominators
open Filter Topology
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
variable {R K I : Type} [CommRing R] [Field K] [NumberField K] [Fintype I]

def charge (f : R →+* K) (w : Place K) :=
  if ∀ x, w.abv (f x) ≤ 1 then 0 else step w

def cost (f : R →+* K) := ∑ᶠ w : Place K, w.weight * charge f w

/-- All elements are integral and every unit stays a unit at an uncharged
finite place. This includes denominators inverted when choosing R. -/
theorem good (f : R →+* K) (v : FinPlace K) (hv : charge f v.place = 0) :
    (∀ x, v.abv (f x) ≤ 1) ∧ ∀ x : R, IsUnit x → v.abv (f x) = 1 := by
  have h : ∀ x, v.abv (f x) ≤ 1 := by
    unfold charge at hv
    split at hv
    · assumption
    · exact ((step_fin_pos v).ne' hv).elim
  refine ⟨h,fun x hx => (h x).antisymm ?_⟩
  obtain ⟨y,hy⟩ := hx.exists_right_inv
  have he := mul_le_of_le_one_right (v.abv.nonneg (f x)) (h y)
  rwa [← map_mul,← map_mul,hy,map_one,map_one] at he

omit [Fintype I] in
theorem charge_zero (f : R →+* K) {g : I → R} (hg : Algebra.adjoin ℤ (Set.range g) = ⊤)
    {w : Place K} (h : ∀ i, w.abv (f (g i)) ≤ 1) : charge f w = 0 := by
  cases w with
  | inf _ => unfold charge; split <;> rfl
  | fin v =>
    apply ite_eq_left
    intro x
    have hx : x ∈ Algebra.adjoin ℤ (Set.range g) := by rw [hg]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem _ he =>
      obtain ⟨i,rfl⟩ := he
      exact h i
    | algebraMap z =>
      rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
      simpa using v.abv_le_one (z : NumberField.RingOfIntegers K)
    | add a b _ _ ha hb =>
      rw [map_add]
      exact (v.isNonarchimedean _ _).trans (max_le ha hb)
    | mul a b _ _ ha hb =>
      rw [map_mul,map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) ha).trans hb

/-- The bound does not involve the degree of K. Only the chosen generators
enter, even though R itself need not be finite as a ℤ-module. -/
theorem cost_bound (f : R →+* K) {g : I → R} (hg : Algebra.adjoin ℤ (Set.range g) = ⊤) :
    Function.HasFiniteSupport (charge f) ∧ 0 ≤ cost f ∧ cost f ≤ ∑ i, 2 * height (f (g i)) := by
  have hf : Function.HasFiniteSupport (charge f) :=
    eventually_cofinite.mp ((eventually_all.mpr (fun i => Place.eventually_le_one (f (g i)))).mono
      fun _ h => charge_zero f hg h)
  have hc (w : Place K) : 0 ≤ charge f w := by
    unfold charge; split
    · exact le_rfl
    · exact step_nonneg _
  refine ⟨hf,finsum_nonneg fun w => mul_nonneg w.weight_pos.le (hc w),?_⟩
  let b (i : I) (w : Place K) := w.weight * |Real.log (w.abv (f (g i)))|
  have hs (i) : Function.HasFiniteSupport (b i) :=
    (Place.hasFiniteSupport_log (f (g i))).subset fun w hw hz => hw (by simp [b,hz])
  have ht : cost f ≤ ∑ᶠ w : Place K, ∑ i, b i w := by
    refine finsum_le_finsum (hf.mul_right _) (Function.HasFiniteSupport.sum hs _) (fun w => ?_)
    have hp (j : I) (_ : j ∈ Finset.univ) : 0 ≤ b j w :=
      mul_nonneg w.weight_pos.le (abs_nonneg _)
    by_cases hu : ∀ i, w.abv (f (g i)) ≤ 1
    · rw [charge_zero f hg hu,mul_zero]; exact Finset.sum_nonneg hp
    obtain ⟨i,hi⟩ := not_forall.mp hu
    have hl := lt_of_not_ge hi
    have hstep := (ticks w _).le_abs_log (zero_lt_one.trans hl) hl.ne'
    refine le_trans ?_ (Finset.single_le_sum hp (Finset.mem_univ i))
    apply mul_le_mul_of_nonneg_left _ w.weight_pos.le
    unfold charge; split
    · exact abs_nonneg _
    · exact hstep
  rw [finsum_sum_comm _ (fun w i => b i w) (fun i _ => hs i)] at ht
  simpa only [b, ArithmeticLimit.abs_log_sum] using ht

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ}

/-- Simultaneous specialization with exceptional total weight o(H).
The domains U of the maps may omit a small set of stages. At every
remaining stage the charged finite places work for the entire ring. -/
theorem good_reduction [Algebra.FiniteType ℤ R]
    (hh : Tendsto H u atTop) (g : R →+* Ultrafield u F)
    (hs : ∀ x, g x ∈ Sequences.small hh) :
    ∃ U ∈ u, ∃ e : ∀ i ∈ U, R →+* F i,
      (∀ x : R, ∀ᶠ i in u, ∀ hi : i ∈ U, e i hi x = (g x).rep i) ∧
      (∀ i (hi : i ∈ U), Function.HasFiniteSupport (charge (e i hi))) ∧
      Tendsto (fun i => (if hi : i ∈ U then cost (e i hi) else 0) / H i) u (𝓝 0) := by
  obtain ⟨U,hU,e,he⟩ := spread g
  obtain ⟨s,hs'⟩ := (inferInstance : Algebra.FiniteType ℤ R).1
  let a : s → R := Subtype.val
  have ha : Algebra.adjoin ℤ (Set.range a) = ⊤ := by
    simpa only [a,Subtype.range_coe_subtype,Finset.setOfPred_mem] using hs'
  refine ⟨U,hU,e,he,fun i hi => (cost_bound (e i hi) ha).1,?_⟩
  have hb : Tendsto (fun i => (∑ j, 2 * height ((g (a j)).rep i)) / H i) u (𝓝 0) := by
    simp only [Finset.sum_div,mul_div_assoc]
    have ht (j : s) : Tendsto (fun i => height ((g (a j)).rep i) / H i) u (𝓝 0) := hs _
    simpa using (tendsto_finsetSum (s := Finset.univ) fun j _ => (ht j).const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [hU,hh.eventually (eventually_ge_atTop 0)] with i hi hp
    rw [dite_eq_left hi]
    exact div_nonneg (cost_bound _ ha).2.1 hp
  · filter_upwards [hU,hh.eventually (eventually_ge_atTop 0),
      eventually_all.mpr (fun j => he (a j))] with i hi hp hj
    rw [dite_eq_left hi]
    refine div_le_div_of_nonneg_right ?_ hp
    refine (cost_bound _ ha).2.2.trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => by rw [hj j hi]

end Denominators

end VojtaGVF.Specialization
