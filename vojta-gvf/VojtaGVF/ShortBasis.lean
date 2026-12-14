module

public import VojtaGVF.Euler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Descent

section StageVectors
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

variable (φ : E →+* Ultrafield u F)
local notation "θ" => algebraMap M E
local notation "U" => Ultrafield.mk (u := u) (F := F)

local notation "P" => forward hh B ψ (s := s)
local notation "Q" => back hh B (fun j : Index B s => frame B j) ψ
local notation "X" => input hh B ψ (s := s)

variable {A : Type} (Y : A → E) (Z : A → ∀ n, F n)

def evaluations (S : ℕ) (n : ι) (j : Index B s) (b : Basis I ℚ (I → ℚ)) (i : I) (a : A) :=
  (clear S : F n) * pair (R B φ n j (Y a)) (b i)

theorem at_stage {n : ι} {S r : ℕ} (hd : finrank ℚ (F n) ≤ r) (hr : r ≤ S)
    {C L T : ℝ} (hc : 0 ≤ C) (hs : C ≤ S) (hs' : C ^ r ≤ S)
    (ht : (clear S : ℝ) * (Fintype.card I * (C * Real.exp L)) ≤ Real.exp T)
    (sel : Place ℚ → Index B s) (b : Basis I ℚ (I → ℚ))
    (hb : Short.Vectors sel (P n) (Q n) (atIndex X n) ∅ b)
    (he : ∀ i k, |(b i k : ℝ)| ≤ Real.exp L)
    (hw : ∀ (w : Place (F n)) (a : A) (i : I),
      w.abv (R B φ n (sel (below w)) (Y a) i) ≤ C)
    (hp : ∀ j l : Index B s, ∀ a v,
      pair (R B φ n j (Y a)) v = pair (R B φ n l (Y a)) ((P n j * Q n l)ᵀ *ᵥ v))
    (hθ : ∀ w : FinPlace (F n), S < w.resPrime.val →
      ∀ (j : Index B s) (a : A), (∀ i, w.abv (R B φ n j (Y a) i) ≤ 1) →
        w.abv (theta hh B ψ φ n j (Y a) w - Tame.value w (Z a n)) ≤ w.abv w.resPrime.val) :
    Admissible (fun a => Z a n) S (evaluations B φ Y S n (sel Short.arch) b) T := by
  have hf (w : FinPlace (F n)) (a i) :
      w.abv (R B φ n (sel (prime w).place) (Y a) i) ≤ C := by
    have h := hw w.place a i
    rwa [below_fin] at h
  have hi (w : FinPlace (F n)) (h : S < w.resPrime.val) (a i) :
      w.abv (R B φ n (sel (prime w).place) (Y a) i) ≤ 1 :=
    integral_of_bound hd (hs'.trans_lt (by exact_mod_cast h)) (hf w a i)
  choose c hv using fun i w => (hb i w).2 (Finset.notMem_empty _)
  refine ⟨?_,?_,⟨fun i v => (clear S : ℤ) * c i v,?_⟩,?_⟩
  · intro w i a
    have ha (k) : w (R B φ n (sel Short.arch) (Y a) k) ≤ C := by
      have h := hw (.inf w) a k
      rwa [below_inf, Place.abv_inf] at h
    rw [evaluations,map_mul,w.map_natCast]
    exact (mul_le_mul_of_nonneg_left (pair_arch w ha (he i) (Real.exp_pos L).le)
      (Nat.cast_nonneg _)).trans ht
  · intro w h i a
    rw [evaluations,hp _ (sel (prime w).place)]
    exact clear_integral w h hs (pair_bound w (hf w a) hc (fun k => (hv i (prime w) k).1))
  · intro w h i a
    rw [evaluations,hp _ (sel (prime w).place)]
    exact scale_mod w
      (pair_bound w (hi w h a) zero_le_one (fun k => (hv i (prime w) k).1))
      (replace_mod w (pair_mod w (hi w h a) (Short.euler sel (atIndex X n) (prime w)) (c i (prime w))
        (fun k => (hv i (prime w) k).2)) (hθ w h _ a (hi w h a))) _
  · exact fun w h => ((e_le_degree w).trans hd).trans_lt (hr.trans_lt h)

end StageVectors

section RawShort
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {ι M E I J : Type} [Field M] [Field E] [CharZero M] [CharZero E]
  [Algebra M E] [Algebra.IsAlgebraic M E]
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  [Fintype I] [DecidableEq I]
  (B : Basis I M Ω[M⁄ℚ]) (ψ : M →+* Global.L (Rational ι) hh)

open OAI.NumberTheory.Transcendence.Fields
variable {s : Finset M}

variable (φ : E →+* Ultrafield u F)

variable {A : Type} [Fintype A] {Y : A → E} {Z : A → ∀ n, F n}
  [Algebra.EssFiniteType ℚ M] {ψ φ} {r : ℕ} (h : Over hh ψ φ) (hd : ∀ n, finrank ℚ (F n) ≤ r)

include hh in
private lemma arch_cost (S : ℕ) (m : ℕ) (C : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in u, (clear S : ℝ) * (m * (C * Real.exp (ε / 2 * H n))) ≤ Real.exp (ε * H n) := by
  have h₂ := half_pos hp
  filter_upwards [hh.eventually (eventually_gt_atTop ((clear S * (m * C)) / (ε / 2)))] with n hn
  have h : (clear S : ℝ) * (m * C) ≤ Real.exp (ε / 2 * H n) :=
    le_trans (by linarith only [(div_lt_iff₀ h₂).mp hn]) (Real.add_one_le_exp _)
  rw [← mul_assoc (m : ℝ) C,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

include hd h in
/-- Simultaneous control of any finite list of logarithmic differentials.
Here the family is still indexed by a basis over the rational base. -/
theorem raw_short {z : I → M} (hz : IsTranscendenceBasis ℚ z)
    (hy : ∀ a, Ultrafield.mk (u := u) (Z a) = φ (Y a)) (L : ℕ) :
    let D := kaehlerBasis hz
    ∃ (s : Finset M) (S : ℕ), L ≤ S ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in u, ∃ (j : Index D s) (b : Basis I ℚ (I → ℚ)),
        Admissible (fun a => Z a n) S (evaluations D φ Y S n j b) (ε * H n) := by
  classical
  let D := kaehlerBasis hz
  obtain ⟨s,C,hj,hC,hw⟩ := bound_rows hh h Y hz
  let := Fintype.ofFinite (Index D s)
  obtain ⟨c,hc⟩ := uniform_reduction hh D h hd hy s
  obtain ⟨S,hS⟩ := exists_nat_gt (max (max (L : ℝ) r) (max (max C (C ^ r)) c))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hS.le
  obtain ⟨hL,hr⟩ := max_le_iff.mp h₁
  obtain ⟨h₃,hs⟩ := max_le_iff.mp h₂
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₃
  refine ⟨s,S,by exact_mod_cast hL,fun ε hp => ?_⟩
  have hq := Short.rational hh D (fun j : Index D s => frame D j) ψ
    (frame_eq D) (elements_ne D) (forward_rep hh D ψ)
    (X := input hh D ψ) (fun _ _ => Ultrafield.mk_rep _) ∅ (half_pos hp)
  filter_upwards [hw,hc,hq,arch_cost hh S (Fintype.card I) C hp,
    eventually_all.mpr fun j : Index D s => eventually_all.mpr fun l : Index D s =>
      eventually_all.mpr fun a => push hh D ψ φ h j l (Y a)] with n hw hc hq ht he
  obtain ⟨sel,hsel⟩ := hw
  obtain ⟨b,hb,he'⟩ := hq sel
  refine ⟨sel Short.arch,b,at_stage hh D ψ φ Y Z (hd n) (by exact_mod_cast hr)
    (zero_le_one.trans hC) h₄ h₅ ht sel b hb he' hsel he fun w hp => ?_⟩
  exact hc w (hs.trans_lt (by exact_mod_cast hp))

end RawShort

section SelectBasis
open Filter Topology Module
open Adelic MovingLine

variable {D I K : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Field K]

omit [Fintype I] [DecidableEq I] [DecidableEq D] in
private lemma select {V : I → D → K} (h : ⊤ ≤ Submodule.span K (Set.range V)) :
    ∃ (b : Basis D K (D → K)) (e : D → I), ∀ d, b d = V (e d) := by
  let b := Basis.ofSpan h
  let t := b.indexEquiv (Pi.basisFun K D)
  choose e he using fun d : D => Basis.ofSpan_subset h (Set.mem_range_self (t.symm d))
  exact ⟨b.reindex t,e,fun d => (Basis.reindex_apply _ _ _).trans (he d).symm⟩

omit [DecidableEq I] in
lemma select_columns (W : Matrix D I K) {U : Matrix I D K} (h : W * U = 1) :
    ∃ (b : Basis D K (D → K)) (e : D → I), ∀ d k, b d k = W k (e d) := by
  have hs : ⊤ ≤ Submodule.span K (Set.range Wᵀ) := by
    intro x _
    have he : x = ∑ i, (U *ᵥ x) i • Wᵀ i := by
      calc
        _ = W *ᵥ (U *ᵥ x) := by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
        _ = _ := by ext d; simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨b,e,hb⟩ := select hs
  exact ⟨b,e,fun d k => congrFun (hb d) k⟩

variable [CharZero K]

/-- The image of a rational basis by a matrix with right inverse spans
over K. Multiplication by the fixed clearing factor preserves the rank. -/
theorem select_vectors (W : Matrix D I K) (h : ∃ U : Matrix I D K, W * U = 1)
    (b : Basis I ℚ (I → ℚ)) (S : ℕ) :
    ∃ (v : Basis D K (D → K)) (e : D → I),
      ∀ d k, v d k = (clear S : K) * pair (W k) (b (e d)) := by
  let f := algebraMap ℚ K
  let B := Pi.basisFun ℚ I
  let P := (B.toMatrix b).map f
  let Q := (b.toMatrix B).map f
  have hp : P * Q = 1 := by
    unfold P Q
    rw [← Matrix.map_mul,
      Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self,Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨U,hu⟩ := h
  have h0 : (clear S : K) ≠ 0 := Nat.cast_ne_zero.mpr (clear_ne S)
  have hm : ((clear S : K) • (W * P)) * ((clear S : K)⁻¹ • (Q * U)) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ h0,one_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc P,hp,Matrix.one_mul,hu]
  obtain ⟨v,e,hv⟩ := select_columns _ hm
  refine ⟨v,e,fun d k => ?_⟩
  rw [hv,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [P,B,Basis.toMatrix_apply,Matrix.map_apply,Pi.basisFun_repr]
  rfl

end SelectBasis

section Rank
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {I K E D : Type} [Field K] [CharZero K] [Field E] [CharZero E]
  [Algebra K E] [Fintype D] [DecidableEq D] [Fintype I]
  (T : Basis D K Ω[K⁄ℚ]) (W : Basis I E Ω[E⁄ℚ])

def pullback : Matrix D I E :=
  Matrix.of fun d i => W.coord i (change K E (T d))

omit [Fintype D] in
theorem full_rank : ∃ U : Matrix I D E, pullback T W * U = 1 := by
  choose g hg using fun d => exists_extend_dual E ((Algebra.linearMap K E).comp (T.coord d))
  refine ⟨Matrix.of fun i d => g d (W i),?_⟩
  ext d k
  have h : g k (change K E (T d)) = if d = k then 1 else 0 := by
    change g k (KaehlerDifferential.map ℚ ℚ K E (T d)) = _
    rw [hg]
    simp [Basis.coord_apply,Finsupp.single_apply]
  rw [Matrix.one_apply,← h,← W.sum_repr (change K E (T d)),map_sum,Matrix.mul_apply]
  simp [pullback,Basis.coord_apply]

omit [DecidableEq D] [Fintype I] in
theorem dlog_pull (y : K) (i : I) :
    W.coord i (dlog ℚ (algebraMap K E y)) =
      ∑ d, algebraMap K E (T.coord d (dlog ℚ y)) * pullback T W d i := by
  have he : dlog ℚ (algebraMap K E y) = change K E (dlog ℚ y) := (map_dlog ℚ E y).symm
  conv_lhs => rw [he,← T.sum_repr (dlog ℚ y),map_sum,map_sum]
  simp only [LinearMap.map_smulₛₗ,map_smul,smul_eq_mul,Basis.coord_apply,pullback,Matrix.of_apply]

end Rank

section StageRank
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {ι E I D : Type} [Field E] [Fintype I] [Fintype D] [DecidableEq D]
  {F : ι → Type} [∀ n, Field (F n)] {u : Ultrafilter ι} (φ : E →+* Ultrafield u F)

local notation "mk" => Ultrafield.mk (u := u) (F := F)

def specialize (W : Matrix D I E) (n : ι) : Matrix D I (F n) :=
  W.map fun x => (φ x).rep n

omit [Fintype D] [DecidableEq D] in
lemma dot {a b : I → E} {x y : ∀ n, I → F n}
    (ha : ∀ i, mk (fun n => x n i) = φ (a i)) (hb : ∀ i, mk (fun n => y n i) = φ (b i)) :
    mk (fun n => x n ⬝ᵥ y n) = φ (a ⬝ᵥ b) := by
  unfold dotProduct
  rw [mk_sum (fun n i => x n i * y n i),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change mk ((fun n => x n i) * fun n => y n i) = _
  rw [map_mul,ha,hb,map_mul]

theorem specialize_rank {W : Matrix D I E} (h : ∃ U : Matrix I D E, W * U = 1) :
    ∀ᶠ n in u, ∃ U : Matrix I D (F n), specialize φ W n * U = 1 := by
  obtain ⟨U,hu⟩ := h
  have e (d k : D) : ∀ᶠ n in u, (specialize φ W n * specialize φ U n) d k =
      (1 : Matrix D D (F n)) d k := by
    refine (Ultrafield.mk_eq_mk (u := u) (F := F)
      (x := fun n => (specialize φ W n * specialize φ U n) d k)
      (y := fun n => (1 : Matrix D D (F n)) d k)).mp ?_
    have e := dot φ (a := W d) (b := Uᵀ k)
      (x := fun n => specialize φ W n d) (y := fun n => (specialize φ U n)ᵀ k)
      (fun _ => Ultrafield.mk_rep _) (fun _ => Ultrafield.mk_rep _)
    change mk (fun n => (specialize φ W n * specialize φ U n) d k) = φ ((W * U) d k) at e
    rw [e,hu]
    by_cases h : d = k
    · simp only [Matrix.one_apply,h,↓reduceIte,map_one]
      exact (map_one (Ultrafield.mk (u := u) (F := F))).symm
    · simp only [Matrix.one_apply,h,↓reduceIte,map_zero]
      exact (map_zero (Ultrafield.mk (u := u) (F := F))).symm
  filter_upwards [eventually_all.mpr (fun d => eventually_all.mpr (e d))] with n hn
  exact ⟨specialize φ U n,Matrix.ext hn⟩

end StageRank

section DescendFamily
open Filter Topology Module KaehlerDifferential
open Adelic MovingLine Cotangent

variable {A I D K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

lemma descend_family [NumberField K] (W : Matrix D I K)
    (h : ∃ U : Matrix I D K, W * U = 1) (b : Basis I ℚ (I → ℚ))
    {x : A → K} {S : ℕ} {T : ℝ} {L : A → D → K}
    (ha : Admissible x S (fun i a => (clear S : K) * pair ((L a) ᵥ* W) (b i)) T) :
    ∃ v : Basis D K (D → K), Admissible x S (fun d a => L a ⬝ᵥ v d) T := by
  obtain ⟨v,e,hv⟩ := select_vectors W h b S
  have he (d : D) : v d = (clear S : K) • (W *ᵥ (algebraMap ℚ K ∘ b (e d))) :=
    funext (hv d)
  refine ⟨v,?_⟩
  simp_rw [he,dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec]
  exact ha.reindex e

variable {ι M E : Type} [Field M] [Field E] [CharZero M] [CharZero E] [CharZero K]
  [Algebra M E] [Algebra.IsAlgebraic M E] [Algebra K E]
  {F : ι → Type} [∀ n, Field (F n)] {u : Ultrafilter ι}
  (B : Basis I M Ω[M⁄ℚ]) (φ : E →+* Ultrafield u F)
  (T : Basis D K Ω[K⁄ℚ]) {s : Finset M}

omit [DecidableEq D] in
lemma specialize_dlog (j : Index B s) (y : K) (L : ∀ n, D → F n)
    (h : ∀ d, Ultrafield.mk (u := u) (fun n => L n d) =
      φ (algebraMap K E (T.coord d (dlog ℚ y)))) :
    ∀ᶠ n in u, R B φ n j (algebraMap K E y) =
      L n ᵥ* specialize φ (pullback T (extend (frame B j) E)) n := by
  let W := extend (frame B j) E
  have he (i : I) := dot φ (a := fun d => algebraMap K E (T.coord d (dlog ℚ y)))
    (b := (pullback T W).col i) (x := L)
    (y := fun n => (specialize φ (pullback T W) n).col i)
    h (fun _ => Ultrafield.mk_rep _)
  have hi (i : I) : ∀ᶠ n in u, R B φ n j (algebraMap K E y) i =
      (L n ᵥ* specialize φ (pullback T W) n) i := by
    refine (Ultrafield.mk_eq_mk (u := u) (F := F)
      (x := (φ (row B j (algebraMap K E y) i)).rep)
      (y := fun n => L n ⬝ᵥ (specialize φ (pullback T W) n).col i)).mp ?_
    rw [Ultrafield.mk_rep,he]
    exact congrArg φ (dlog_pull T W y i)
  exact (eventually_all.mpr hi).mono fun n hn => funext hn

end DescendFamily

section ShortBasis
open Filter Topology Module KaehlerDifferential
open Adelic OAI.NumberTheory.Transcendence.Fields

variable {K A D ι : Type} [Field K] [CharZero K] [Fintype A] [Fintype D]
  {F : ι → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  {r : ℕ} (hd : ∀ n, finrank ℚ (F n) ≤ r)
  (T : Basis D K Ω[K⁄ℚ]) (y : A → K)
  (Z : ∀ n, A → F n) (L : ∀ n, A → D → F n)
include hd

theorem short_over {M E : Type} [Field M] [CharZero M] [Algebra.EssFiniteType ℚ M]
    [Field E] [CharZero E] [Algebra M E] [Algebra.IsAlgebraic M E] [Algebra K E]
    {ψ : M →+* Global.L (Rational ι) hh} {φ : E →+* Ultrafield u F} (h : Over hh ψ φ)
    (hz : ∀ a, Ultrafield.mk (fun n => Z n a) = φ (algebraMap K E (y a)))
    (hl : ∀ a d, Ultrafield.mk (fun n => L n a d) =
      φ (algebraMap K E (T.coord d (dlog ℚ (y a))))) (m : ℕ) :
    ∃ S : ℕ, m ≤ S ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, ∃ b : Basis D (F n) (D → F n),
      Admissible (Z n) S (fun i a => L n a ⬝ᵥ b i) (ε * H n) := by
  classical
  obtain ⟨I,_,x,hx⟩ := Marked.finite_basis M
  let B := kaehlerBasis hx
  let Y := algebraMap K E ∘ y
  obtain ⟨s,S,hm,hb⟩ := raw_short hh h hd (Y := Y) (Z := fun a n => Z n a) hx hz m
  let W (j : Index B s) := extend (frame B j) E
  refine ⟨S,hm,fun ε hp => ?_⟩
  filter_upwards [hb ε hp,
    eventually_all.mpr fun j => specialize_rank φ (full_rank T (W j)),
    eventually_all.mpr fun j : Index B s => eventually_all.mpr fun a =>
      specialize_dlog B φ T j (y a) (fun n => L n a) (hl a)] with n hn hu he
  obtain ⟨j,b,hb⟩ := hn
  refine descend_family _ (hu j) b ?_
  unfold W
  simp_rw [← he j]
  exact hb

variable [Algebra.EssFiniteType ℚ K]

/-- The bounded-degree short basis in arbitrary generic coordinates.
The cutoff is fixed before the sequence is chosen. No nonzero-rank
assumption is needed. Z and L are arbitrary representatives. -/
theorem short_basis (g : K →+* Global.L F hh)
    (hz : ∀ a, Ultrafield.mk (fun n => Z n a) = (g (y a)).val)
    (hl : ∀ a d, Ultrafield.mk (fun n => L n a d) = (g (T.coord d (dlog ℚ (y a)))).val)
    (m : ℕ) :
    ∃ S : ℕ, m ≤ S ∧ ∃ (f : ι → ℝ) (b : ∀ n, Basis D (F n) (D → F n)),
      (∀ᶠ n in u, 0 ≤ f n ∧ Admissible (Z n) S (fun i a => L n a ⬝ᵥ b n i) (f n)) ∧
        Tendsto (fun n => f n / H n) u (𝓝 0) := by
  let := (base hh F).toAlgebra
  obtain ⟨M,hM,E,hE,θ,hθ⟩ := rational_base hh hd g
  let := θ.toAlgebra
  have h : Over hh M.val.toRingHom E.val.toRingHom := fun _ => rfl
  obtain ⟨S,hm,hb⟩ := short_over hh hd T y Z L h
    (fun a => (hz a).trans (hθ _).symm) (fun a d => (hl a d).trans (hθ _).symm) m
  have : ∀ n, Nonempty (Basis D (F n) (D → F n)) := fun _ => ⟨Pi.basisFun _ _⟩
  exact ⟨S,hm,Short.slow hh (Y := fun n => Basis D (F n) (D → F n))
    (fun n t b => Admissible (Z n) S (fun i a => L n a ⬝ᵥ b i) t) hb⟩

end ShortBasis

end VojtaGVF.Descent
