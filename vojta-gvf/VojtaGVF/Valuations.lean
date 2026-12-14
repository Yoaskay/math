module

public import VojtaGVF.Selection
public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import all OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry

@[expose] public section
noncomputable section

section RationalBase
open Filter Topology Polynomial Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Descent
open Adelic Sequences

variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hh : Tendsto H u atTop)

local notation "U" => Ultrafield u F
local notation "L" => Global.L (Rational ι) hh

def base (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    L →+* Ultrafield u F :=
  (Ultrafield.map (fun i => algebraMap ℚ (F i))).comp (Ultrafield.bddHeight hh).subtype

lemma base_mk {x : L} {a : ι → ℚ} (h : Ultrafield.mk a = x.val) :
    base hh F x = Ultrafield.mk (fun i => algebraMap ℚ (F i) (a i)) := by
  change Ultrafield.map _ x.val = _
  rw [← h,Ultrafield.map_mk]

variable {r : ℕ} (hd : ∀ i, finrank ℚ (F i) ≤ r)
include hd in
/-- Adjoining conjugate labels is algebraic over the rational bounded
height field. Use the coefficients of the actual minimal polynomials. -/
theorem algebraic (x : Global.L F hh) :
    letI := (base hh F).toAlgebra
    IsAlgebraic L (x.val : U) := by
  let := (base hh F).toAlgebra
  let y := x.val.rep
  let p n := minpoly ℚ (y n)
  have deg (n) : (p n).natDegree ≤ r := (minpoly.natDegree_le (A := ℚ) (y n)).trans (hd n)
  have coeffs (j : ℕ) :
      Ultrafield.mk (u := u) (fun n => (p n).coeff j) ∈
        Ultrafield.bddHeight (F := Rational ι) hh := by
    obtain ⟨c,hc⟩ := Ultrafield.mem_bddHeight.mp x.property
    refine Ultrafield.mk_mem_bddHeight.mpr ⟨(r : ℝ) * (Real.log 2 + c),?_⟩
    filter_upwards [hc,hh.eventually (eventually_ge_atTop 1)] with n hn he
    let f : F n →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    have h := affineHeight_minpoly_le (f (y n))
    rw [minpoly.algHom_eq f f.injective,height_map f] at h
    rw [mul_assoc,add_mul]
    refine (height_le_affineHeight (p n).finite_range_coeff j).trans (h.trans ?_)
    exact mul_le_mul (Nat.cast_le.mpr (deg n))
      (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) he) hn)
      (add_nonneg (Real.log_nonneg (by norm_num)) (height_nonneg _)) (Nat.cast_nonneg _)
  let a : ℕ → L := fun j => ⟨_,coeffs j⟩
  let S := Finset.range (r+1)
  let P : L[X] := ∑ j ∈ S, C (a j) * X ^ j
  refine ⟨P,?_,?_⟩
  · have hm : ∀ᶠ n in u, ∃ i : Fin (r+1), (p n).coeff i.val = 1 :=
      .of_forall fun n => ⟨⟨_,Nat.lt_succ_of_le (deg n)⟩,
        (minpoly.monic (Algebra.IsIntegral.isIntegral (y n))).coeff_natDegree⟩
    obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hm
    have ha : a i.val = 1 := by
      apply Subtype.ext
      exact (Ultrafield.mk_eq_mk (x := fun n => (p n).coeff i.val)
        (y := (1 : ι → ℚ))).mpr hi |>.trans (map_one _)
    have hp : P.coeff i.val = 1 := by
      simp [P,S,i.isLt,ha]
    intro h
    simp [h] at hp
  · have h : (∑ j ∈ S, fun n => algebraMap ℚ (F n) ((p n).coeff j) * y n ^ j) = (0 : ∀ n, F n) := by
      funext n
      rw [Finset.sum_apply]
      have he := minpoly.aeval ℚ (y n)
      rw [aeval_eq_sum_range' (p := p n) (Nat.lt_succ_of_le (deg n))] at he
      simpa only [Algebra.smul_def,S,Pi.zero_apply,Nat.succ_eq_add_one] using he
    unfold P
    rw [map_sum,← map_zero (Ultrafield.mk (u := u) (F := F)),← h,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,aeval_C,map_pow,aeval_X]
    change base hh F (a j) * x.val ^ j =
      Ultrafield.mk ((fun i => algebraMap ℚ (F i) ((p i).coeff j)) * y ^ j)
    rw [map_mul,map_pow,base_mk hh (a := fun n => (p n).coeff j) rfl,
      show Ultrafield.mk y = x.val from Ultrafield.mk_rep _]

open IntermediateField
include hd in
/-- A finite extension E of a finitely generated rational base M.
Both the original data and the base live in the given family F, with
no choice of labels of all conjugates. -/
theorem rational_base {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (ψ : K →+* Global.L F hh) :
    letI := (base hh F).toAlgebra
    ∃ M : IntermediateField ℚ L, Algebra.EssFiniteType ℚ M ∧
      ∃ E : IntermediateField M U, FiniteDimensional M E ∧
        ∃ θ : K →+* E, ∀ x, E.val (θ x) = (ψ x).val := by
  let := (base hh F).toAlgebra
  let g := (Ultrafield.bddHeight hh).subtype.comp ψ
  obtain ⟨s,hs⟩ := fg_top ℚ K
  have ha (x : s) : ¬ AlgebraicIndependent L (fun _ : Unit => g x) := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h (algebraic hh hd (ψ x))
  obtain ⟨M,hM,_,hm⟩ := Charts.finite_relations ∅ (fun x : s => fun _ : Unit => g x) ha
  let z := fun x : s => g x
  let E := adjoin M (Set.range z)
  have hE : FiniteDimensional M E := by
    have := (Set.finite_range z).to_subtype
    apply finiteDimensional_adjoin
    rintro _ ⟨x,rfl⟩
    apply IsAlgebraic.isIntegral
    exact Classical.byContradiction fun h => hm x (algebraicIndependent_unique_type_iff.mpr h)
  have ht : (⊤ : IntermediateField ℚ K) ≤ (E.restrictScalars ℚ).comap g.toRatAlgHom := by
    rw [← hs, adjoin_le_iff]
    exact fun x hx => subset_adjoin M (Set.range z) ⟨⟨x,hx⟩,rfl⟩
  exact ⟨M,hM,E,hE,g.codRestrict E (fun x => ht (show x ∈ (⊤ : IntermediateField ℚ K) from
    mem_top)),fun _ => rfl⟩

end VojtaGVF.Descent

end RationalBase

section Valuations
open Filter Topology
open OAI.NumberTheory.Transcendence
namespace VojtaGVF.Intrinsic
open Adelic Sequences

variable {M E I J : Type} [Field E] (base : M → E)

/-- Extension of signed tests. The comparisons include non-membership,
which is needed to detect positivity of a contact. -/
theorem finite_pattern (s : Finset E) :
    ∃ t : Finset M, ∀ V : ValuationSubring E, (∀ c ∈ t, base c ∈ V) →
      ∃ O : ValuationSubring E, (∀ c, base c ∈ O) ∧
        ∀ x ∈ s, (x ∈ O ↔ x ∈ V) := by
  by_contra! bad
  choose V ha hb using bad
  let u := Ultrafilter.of (atTop : Filter (Finset M))
  obtain ⟨v,hv⟩ := RZ.ufp (u.map fun t => (⟨V t⟩ : RZ E))
  have he (x : E) : x ∈ v.ring ↔ ∀ᶠ t in u, x ∈ V t :=
    hv (RZ.basic x) (Set.mem_range_self x)
  have hc (c : M) : base c ∈ v.ring := by
    apply (he _).mpr
    filter_upwards [(eventually_ge_atTop ({c} : Finset M)).filter_mono
      (Ultrafilter.of_le _)] with t ht
    exact ha t c (ht (Finset.mem_singleton_self c))
  have hall : ∀ᶠ t in u, ∀ x ∈ s, (x ∈ v.ring ↔ x ∈ V t) := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    by_cases hx : x ∈ v.ring
    · exact ((he _).mp hx).mono fun t ht => iff_of_true hx ht
    · have hn : ∀ᶠ t in u, x ∉ V t :=
        Ultrafilter.compl_mem_iff_notMem.mpr (mt (he _).mpr hx)
      exact hn.mono fun t ht => iff_of_false hx ht
  obtain ⟨t,ht⟩ := hall.exists
  obtain ⟨x,hx,hn⟩ := hb t v.ring hc
  rcases hn with ⟨h,g⟩ | ⟨h,g⟩
  · exact g ((ht x hx).mp h)
  · exact h ((ht x hx).mpr g)

end VojtaGVF.Intrinsic

namespace VojtaGVF.SmallField
open Charts Marked

variable {M E I R T U W : Type} [Field M] [Field E] [Algebra M E]

omit [Field M] [Algebra M E] in
/-- A finite list of valuative tests works after retaining only finitely
many base constants. Use the absolute Riemann–Zariski space twice. -/
theorem finite_tests {B : Type} (a : M → E) (test : B → Finset E)
    (h : ∀ O : ValuationSubring E, (∀ c, a c ∈ O) →
      ∃ b, ∀ x ∈ test b, x ∈ O) :
    ∃ S : Finset M, ∃ t : Finset B, ∀ O : ValuationSubring E, (∀ c ∈ S, a c ∈ O) →
      ∃ b ∈ t, ∀ x ∈ test b, x ∈ O := by
  classical
  let D := Set.range a
  have ho : RZ.over D ⊆ ⋃ b, RZ.over (test b : Set E) := by
    intro v hv
    obtain ⟨b,hb⟩ := h v.ring fun c => (RZ.mem_over.mp hv) (Set.mem_range_self c)
    exact Set.mem_iUnion.mpr ⟨b,fun _ hx => hb _ hx⟩
  obtain ⟨t,ht⟩ := (RZ.isCompact_over D).elim_finite_subcover _
    (fun b => RZ.isOpen_over (test b).finite_toSet) ho
  obtain ⟨s,hs⟩ := Intrinsic.finite_pattern a (t.biUnion test)
  refine ⟨s,t,fun V hV => ?_⟩
  obtain ⟨O,ho,he⟩ := hs V hV
  have hv : (⟨O⟩ : RZ E) ∈ RZ.over D := by
    rintro _ ⟨c,rfl⟩
    exact ho c
  obtain ⟨b,hbt,hb⟩ := Set.mem_iUnion₂.mp (ht hv)
  exact ⟨b,hbt,fun x hx => (he _ (Finset.mem_biUnion.mpr ⟨b,hbt,hx⟩)).mp (hb hx)⟩

variable [CharZero E] [Fintype I] [DecidableEq I] {x : I → E} (hx : IsTranscendenceBasis M x)
  (a : R → E) (b : T → E) (c : U → E) (d : W → E)

/-- a and b compute a height difference, c and d a local Weil function.
A witness chooses two nonvanishing denominator coordinates and a dlog chart. -/
structure Witness (hx : IsTranscendenceBasis M x) (a : R → E) (c : U → E) where
  y : BaseChart hx
  i : R
  j : U
  ha : a i ≠ 0
  hc : c j ≠ 0

variable [Fintype T] [Fintype W]

open scoped Classical in
def tests (s : E) (q : Witness hx a c) : Finset E :=
  (Finset.univ.image q.y.val) ∪
  (Finset.univ.image fun j => b j / (a q.i * (s * relative hx q.y.val))) ∪
  (Finset.univ.image fun r : I × W => d r.2 / (c q.j * q.y.val r.1))

def Covers (s : E) :=
  ∀ O : ValuationSubring E, (∀ r, algebraMap M E r ∈ O) →
    ∃ q : Witness hx a c, ∀ y ∈ tests hx a b c d s q, y ∈ O

end VojtaGVF.SmallField

end Valuations

section CompactPlaces
open Filter Topology Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Descent
open Adelic

variable {ι E : Type} [Field E] {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {φ : E →+* Ultrafield u F}

abbrev Points (F : ι → Type) [∀ i, Field (F i)] := Σ i, Place (F i)
local notation "Z" => Points F

/-- A finite list suffices if every ultrafilter extending a filter
admits a choice on a large set. -/
theorem finite_cover {I B : Type} (l : Filter I) (P : B → I → Prop)
    (h : ∀ v : Ultrafilter I, (v : Filter I) ≤ l → ∃ b, ∀ᶠ i in v, P b i) :
    ∃ S : Finset B, ∀ᶠ i in l, ∃ b ∈ S, P b i := by
  classical
  by_contra! hb
  let f (s : Finset B) := l ⊓ 𝓟 {i | ∀ b ∈ s, ¬ P b i}
  have hn (s) : (f s).NeBot := frequently_iff_neBot.mp (hb s)
  have hd : Directed (· ≥ ·) f := fun a b => ⟨a ∪ b,
    inf_le_inf_left _ (principal_mono.mpr fun _ hi t ht => hi t (Finset.mem_union_left _ ht)),
    inf_le_inf_left _ (principal_mono.mpr fun _ hi t ht => hi t (Finset.mem_union_right _ ht))⟩
  have := iInf_neBot_of_directed' hd hn
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (iInf f)
  have he (s) := hv.trans (iInf_le f s)
  obtain ⟨b,hb⟩ := h v ((he ∅).trans inf_le_left)
  have hm := le_principal_iff.mp ((he {b}).trans inf_le_right)
  obtain ⟨i,hi,hi'⟩ := (hb.and (eventually_mem_set.mpr hm)).exists
  exact hi' b (Finset.mem_singleton_self _) hi

lemma all_places {I : Type} {W : I → Type} {l : Filter I} {P : (Σ i, W i) → Prop}
    (h : ∀ᶠ z in comap Sigma.fst l, P z) : ∀ᶠ n in l, ∀ w, P ⟨n,w⟩ :=
  (eventually_comap.mp h).mono fun n hn w => hn ⟨n,w⟩ rfl

lemma rational_bound (q : ℚ) : ∃ C, ∀ v : Place ℚ, v.abv q ≤ C := by
  obtain ⟨C,hC⟩ := ((eventually_cofinite.mp (Place.eventually_le_one q)).image
    (fun v => v.abv q)).bddAbove
  refine ⟨max 1 C,fun v => ?_⟩
  by_cases h : v.abv q ≤ 1
  · exact le_max_of_le_left h
  exact le_max_of_le_right (hC ⟨v,h,rfl⟩)

variable {I : Type} {v : Ultrafilter I} {σ : I → ι} (h : Tendsto σ v u)
  (w : ∀ i, Place (F (σ i)))

def focus (φ : E →+* Ultrafield u F) :=
  (Ultrafield.reindex σ h).comp φ

def localRing (φ : E →+* Ultrafield u F) :=
  (Bounded.finitePart (fun i => (w i).abv) v).comap (focus h φ)

lemma localRing_iff {x : E} {X : ∀ n, F n} (he : Ultrafield.mk X = φ x) :
    x ∈ localRing h w φ ↔ ∃ C, ∀ᶠ i in v, (w i).abv (X (σ i)) ≤ C := by
  change focus h φ x ∈ Bounded.finitePart (fun i => (w i).abv) v ↔ _
  exact Bounded.mem_finitePart _ (X := fun i => X (σ i)) (by
    rw [focus,RingHom.comp_apply,← he,Ultrafield.reindex_mk])

lemma constants [CharZero E] (q : ℚ) : algebraMap ℚ E q ∈ localRing h w φ := by
  have he : Ultrafield.mk (fun n => algebraMap ℚ (F n) q) = φ (algebraMap ℚ E q) := by
    have eq : (Ultrafield.mk (u := u) (F := F)).comp (algebraMap ℚ (∀ n, F n)) =
        φ.comp (algebraMap ℚ E) := Subsingleton.elim ..
    exact DFunLike.congr_fun eq q
  obtain ⟨C,hC⟩ := rational_bound q
  exact (localRing_iff h w he).mpr ⟨C,.of_forall fun i => (Place.abv_comap _ _ q).symm.trans_le
    (hC ((w i).comap (algebraMap ℚ (F (σ i)))))⟩

end VojtaGVF.Descent

end CompactPlaces

section Expansion
open Filter Topology Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Descent

variable {ι : Type} (M : Type) {E : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} (φ : E →+* Ultrafield u F)

/-- A rational logarithmic expansion, with coefficients in E. -/
structure Expansion (y : E) where
  t : Finset M
  a : t → E
  eq : ∑ i, a i • dlog ℚ (algebraMap M E (i : M)) = dlog ℚ y

lemma expand (y : E) (O : ValuationSubring E) (hO : ∀ q, algebraMap ℚ E q ∈ O) :
    ∃ b : Expansion M y, ∀ i, b.a i ∈ O := by
  have h := dlogIsometry.restrict ℚ M O hO _ (dlog_mem ℚ _ y)
    (by rw [span_dlog_of_algebraic]; trivial)
  rw [← Set.image_univ] at h
  obtain ⟨t,_,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp h
  exact ⟨⟨t,fun i => (c i).val,hc⟩,fun i => (c i).property⟩

variable {M} {y : E}

def amount (b : Expansion M y) (n : ι) (w : Place (F n)) : ℝ :=
  ∑ i, w.abv ((φ (b.a i)).rep n)

variable (M)
/-- Uniform at *every* place, including infinity. The valuation ring
is the finite part over a limit of arbitrarily chosen places. -/
theorem expansions (y : E) : ∃ (S : Finset (Expansion M y)) (C : ℝ), 1 ≤ C ∧
    ∀ᶠ n in u, ∀ w : Place (F n), ∃ b ∈ S, amount φ b n w ≤ C := by
  classical
  let l : Filter (Points F) := comap Sigma.fst (u : Filter ι)
  let P (b : Expansion M y × ℝ) (z : Points F) := amount φ b.1 z.1 z.2 ≤ b.2
  obtain ⟨t,ht⟩ := finite_cover l P (by
    intro v hv
    have hp : Tendsto (fun z : Points F => z.1) v u := tendsto_iff_comap.mpr hv
    let w := fun z : Points F => z.2
    obtain ⟨b,hb⟩ := expand M y (localRing hp w φ) (constants hp w)
    choose c hc using fun i =>
      (localRing_iff hp w (Ultrafield.mk_rep (φ (b.a i)))).mp (hb i)
    refine ⟨(b,∑ i, c i),?_⟩
    filter_upwards [eventually_all.mpr hc] with z hz
    exact Finset.sum_le_sum fun i _ => hz i)
  obtain ⟨C,hC⟩ := (t.finite_toSet.image Prod.snd).bddAbove
  refine ⟨t.image Prod.fst,max 1 C,le_max_left ..,?_⟩
  filter_upwards [all_places ht] with n hn w
  obtain ⟨b,hb,h⟩ := hn w
  exact ⟨_,Finset.mem_image_of_mem _ hb,h.trans (le_max_of_le_right (hC ⟨b,hb,rfl⟩))⟩

end VojtaGVF.Descent

end Expansion
