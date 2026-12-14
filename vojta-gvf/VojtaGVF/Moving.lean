module

public import VojtaGVF.Marked
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

section Moving
open Filter Topology MvPolynomial
namespace VojtaGVF.Moving
open Relations Sequences

variable {I J ι : Type} {H : ι → ℝ} {l : Filter ι}


/-- A moving polynomial of bounded degree with small coefficients. -/
structure SmallPoly (l : Filter ι) (H : ι → ℝ) (P : ι → MvPolynomial I ℚ) : Prop where
  degree : ∃ D, ∀ᶠ n in l, (P n).totalDegree ≤ D
  coeff : ∀ d, Tendsto (fun n => height ((P n).coeff d) / H n) l (𝓝 0)

abbrev R (I : Type) := FractionRing (MvPolynomial I ℚ)
abbrev inc (I : Type) := algebraMap (MvPolynomial I ℚ) (R I)
abbrev vars (I : Type) (i : I) := inc I (X i)

lemma eval_vars (p : MvPolynomial I ℚ) : aeval (vars I) p = inc I p := by
  have he : aeval (vars I) = IsScalarTower.toAlgHom ℚ (MvPolynomial I ℚ) (R I) := by
    ext i
    rw [aeval_X]
    rfl
  rw [he]
  rfl

lemma SmallPoly.mono {P : ι → MvPolynomial I ℚ} (h : SmallPoly l H P) {m : Filter ι} (hm : m ≤ l) :
    SmallPoly m H P :=
  ⟨h.degree.imp (fun _ h => h.filter_mono hm), fun d => (h.coeff d).mono_left hm⟩

variable {x : ι → I → ℚ}
open scoped Classical

/-- A sum over a fixed finite set preserves negligible coefficient height. -/
private lemma light_sum {A : Type} (hh : Tendsto H l atTop)
    (s : Finset A) {a : ι → A → ℚ}
    (ha : ∀ i ∈ s, Tendsto (fun n => height (a n i) / H n) l (𝓝 0)) :
    Tendsto (fun n => height (∑ i ∈ s, a n i) / H n) l (𝓝 0) := by
  have h := (hh.const_div_atTop (Real.log s.card)).add (tendsto_finsetSum s ha)
  simp only [Finset.sum_const_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (height_nonneg _) hn
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  rw [← Finset.sum_div,← add_div]
  exact div_le_div_of_nonneg_right (height_sum_le ..) hn

namespace SmallPoly
variable {P Q : ι → MvPolynomial I ℚ}

lemma const {c : ι → ℚ} (h : Tendsto (fun n => height (c n) / H n) l (𝓝 0)) :
    SmallPoly l H (fun n => MvPolynomial.C (c n) : ι → MvPolynomial I ℚ) := by
  refine ⟨⟨0,.of_forall (fun _ => (totalDegree_C _).le)⟩,fun d => ?_⟩
  by_cases hd : 0 = d
  · simpa [coeff_C,hd] using h
  simp [coeff_C,hd]
  exact tendsto_const_nhds

lemma mul (hh : Tendsto H l atTop) (hp : SmallPoly l H P) (hq : SmallPoly l H Q) :
    SmallPoly l H (fun n => P n * Q n) := by
  obtain ⟨D,hd⟩ := hp.degree
  obtain ⟨E,he⟩ := hq.degree
  refine ⟨⟨D+E,(hd.and he).mono fun n h => (totalDegree_mul ..).trans
    (Nat.add_le_add h.1 h.2)⟩,fun d => ?_⟩
  simp only [coeff_mul]
  apply light_sum hh
  intro j _
  have h := (hp.coeff j.1).add (hq.coeff j.2)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (height_nonneg _) hn
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (height_mul_le ..) hn

lemma one : SmallPoly l H (fun _ => (1 : MvPolynomial I ℚ)) := by
  simpa using (const (I := I) (c := fun _ => 1) (H := H) (l := l) (by simp; exact tendsto_const_nhds))

lemma pow (hh : Tendsto H l atTop) (hp : SmallPoly l H P) (d : ℕ) :
    SmallPoly l H (fun n => P n ^ d) := by
  induction d with
  | zero => simpa using (one (I := I) (l := l) (H := H))
  | succ d ih => simpa only [pow_succ] using mul hh ih hp

lemma prod {B : Type} (hh : Tendsto H l atTop) (s : Finset B) {p : ι → B → MvPolynomial I ℚ}
    (hp : ∀ i, SmallPoly l H (fun n => p n i)) :
    SmallPoly l H (fun n => ∏ i ∈ s, p n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (I := I) (l := l) (H := H))
  | @insert a s ha ih => simpa only [Finset.prod_insert ha] using mul hh (hp a) ih

lemma sum {B : Type} (hh : Tendsto H l atTop) (s : Finset B) {p : ι → B → MvPolynomial I ℚ}
    (hp : ∀ i, SmallPoly l H (fun n => p n i)) :
    SmallPoly l H (fun n => ∑ i ∈ s, p n i) := by
  choose D hD using fun i => (hp i).degree
  refine ⟨⟨s.sup D,?_⟩,fun d => ?_⟩
  · filter_upwards [s.eventually_all.mpr fun i _ => hD i] with n hn
    exact totalDegree_finsetSum_le fun i hi => (hn i hi).trans (Finset.le_sup hi)
  simp only [coeff_sum]
  exact light_sum hh s (fun i _ => (hp i).coeff d)

end SmallPoly

variable [Fintype I]

/-- Direct use of a fixed test degree, valid for any filter. -/
theorem nonzero (hh : Tendsto H l atTop) (hx : DegreeTest l H x)
    {P : ι → MvPolynomial I ℚ} (hp : SmallPoly l H P) (hne : ∀ᶠ n in l, P n ≠ 0) :
    ∀ᶠ n in l, eval (x n) (P n) ≠ 0 := by
  obtain ⟨D,hd⟩ := hp.degree
  obtain ⟨δ,hδ,ht⟩ := hx (D+1) (Nat.succ_pos _)
  let s := shape I D
  have hs := tendsto_finsetSum s (fun d _ => hp.coeff d)
  rw [Finset.sum_const_zero] at hs
  filter_upwards [hd,ht,hne,hh.eventually (eventually_gt_atTop 0),
    hs.eventually (gt_mem_nhds hδ)] with n hn h h0 hn' hsum
  have hsub : (P n).support ⊆ s := support_subset_shape hn
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  rw [← pack_eq hsub]
  rw [← Finset.sum_div] at hsum
  exact h.rational (s := s) (fun d hd =>
    ((mem_shape ..).mp hd).trans (Nat.le_succ _)) ((div_lt_iff₀ hn').mp hsum)
    ⟨d,hsub hd,mem_support_iff.mp hd⟩

section Dominant

/-- A rational map is dominant precisely when its coordinate rational
functions are algebraically independent in the rational function field. -/
def Dominant (P Q : J → MvPolynomial I ℚ) :=
  AlgebraicIndependent ℚ (fun j => inc I (P j) / inc I (Q j))

variable [Fintype J]

/-- Substitute the moving rational functions, clearing all denominators
with the same exponent D, regardless of which terms are zero. -/
def cleared (D : ℕ) (p : MvPolynomial J ℚ) (P Q : J → MvPolynomial I ℚ) :=
  ∑ d ∈ shape J D, C (p.coeff d) * ∏ j, (P j ^ d j * Q j ^ (D - d j))

omit [Fintype I] in
theorem cleared_apply {K : Type} [Field K] [Algebra ℚ K]
    (T : MvPolynomial I ℚ →ₐ[ℚ] K) {D : ℕ} {p : MvPolynomial J ℚ} (hd : p.totalDegree ≤ D)
    (P Q : J → MvPolynomial I ℚ) (hq : ∀ j, T (Q j) ≠ 0) :
    T (cleared D p P Q) =
      aeval (fun j => T (P j) / T (Q j)) p * ∏ j, T (Q j) ^ D := by
  let a := fun j => T (P j) / T (Q j)
  have h : aeval a p = ∑ d ∈ shape J D, algebraMap ℚ K (p.coeff d) * ∏ j, a j ^ d j := by
    conv_lhs => rw [← pack_eq (support_subset_shape hd),pack,map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  change _ = aeval a p * _
  rw [h,cleared,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hD
  have hc : T (C (p.coeff d)) = algebraMap ℚ K (p.coeff d) := T.commutes _
  rw [map_mul,hc,map_prod,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hj := (mem_shape J D d).mp hD
  rw [Finsupp.sum_fintype _ _ (by simp)] at hj
  have he := (Finset.single_le_sum (f := fun j => d j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hj
  rw [map_mul,map_pow,map_pow,show a j = _ from rfl,div_pow]
  conv_rhs => rhs; rw [← Nat.add_sub_of_le he,pow_add]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (hq _))]

omit [Fintype I] in
lemma cleared_ne {P Q : J → MvPolynomial I ℚ} (hm : Dominant P Q) (hq : ∀ j, Q j ≠ 0)
    {D : ℕ} {p : MvPolynomial J ℚ} (hd : p.totalDegree ≤ D) (hp : p ≠ 0) :
    cleared D p P Q ≠ 0 := by
  have hn (j) : aeval (vars I) (Q j) ≠ 0 := by
    rw [eval_vars]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hq j)
  intro he
  have h := cleared_apply (aeval (vars I)) hd P Q hn
  rw [he,map_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn j))
  simp only [eval_vars] at hz
  exact hp (algebraicIndependent_iff.mp hm p hz)

omit [Fintype J] in
/-- An equivalent test using small rational polynomials on all finer
filters. No field of sequences enters either direction of the proof. -/
theorem test_iff (hh : Tendsto H l atTop) :
    DegreeTest l H x ↔ ∀ m : Filter ι, m ≤ l → ∀ P : ι → MvPolynomial I ℚ,
      SmallPoly m H P → (∀ᶠ n in m, P n ≠ 0) → ∀ᶠ n in m, eval (x n) (P n) ≠ 0 := by
  constructor
  · intro hx m hm p hp hn
    exact nonzero (hh.mono_left hm) (hx.subsequence (tendsto_id.mono_left hm)) hp hn
  intro h D _
  by_contra he
  obtain ⟨m,hne,hm,hD⟩ := failure_filter hh he
  obtain ⟨p,hp,hc⟩ := small_equation (hh.mono_left hm) hD
  let P n := MvPolynomial.map (Int.castRingHom ℚ) (p n)
  have hP : SmallPoly m H P := by
    refine ⟨⟨D,?_⟩,fun d => ?_⟩
    · filter_upwards [hp] with n hn
      unfold P
      rw [← pack_eq (support_subset_shape hn.2.1),pack_map]
      exact pack_degree fun d hd => (mem_shape ..).mp hd
    simpa only [P,coeff_map,Int.coe_castRingHom] using hc d
  have hn : ∀ᶠ n in m, P n ≠ 0 := hp.mono fun n hn =>
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ)))).mpr hn.1
  obtain ⟨n,hn,hv⟩ := (hp.and (h m hm P hP hn)).exists
  apply hv
  simpa only [eval₂_eq_eval_map] using hn.2.2

/-- Appendix C, preservation (i). The target may have smaller dimension. -/
theorem dominant (hh : Tendsto H l atTop) (hx : DegreeTest l H x)
    {P Q : ι → J → MvPolynomial I ℚ}
    (hP : ∀ j, SmallPoly l H (fun n => P n j)) (hQ : ∀ j, SmallPoly l H (fun n => Q n j))
    (hn : ∀ᶠ n in l, ∀ j, Q n j ≠ 0) (hd : ∀ᶠ n in l, Dominant (P n) (Q n)) :
    (∀ᶠ n in l, ∀ j, eval (x n) (Q n j) ≠ 0) ∧
    DegreeTest l H (fun n j => eval (x n) (P n j) / eval (x n) (Q n j)) := by
  have hne := eventually_all.mpr fun j => nonzero hh hx (hQ j) (hn.mono fun _ h => h j)
  refine ⟨hne,(test_iff hh).mpr fun m hm p hp hp' => ?_⟩
  obtain ⟨D,hD⟩ := hp.degree
  have hh' := hh.mono_left hm
  have hsmall : SmallPoly m H (fun n => cleared D (p n) (P n) (Q n)) := by
    apply SmallPoly.sum hh'
    exact fun d => SmallPoly.mul hh' (SmallPoly.const (hp.coeff d))
      (SmallPoly.prod hh' Finset.univ fun j => SmallPoly.mul hh'
        (SmallPoly.pow hh' ((hP j).mono hm) (d j))
        (SmallPoly.pow hh' ((hQ j).mono hm) (D - d j)))
  have hnon : ∀ᶠ n in m, cleared D (p n) (P n) (Q n) ≠ 0 := by
    filter_upwards [hD,hp',hd.filter_mono hm,hn.filter_mono hm] with n hd' h0 h h'
    exact cleared_ne h h' hd' h0
  filter_upwards [(test_iff hh).mp hx m hm _ hsmall hnon,hD,hne.filter_mono hm] with n hc hdeg hq
  have he := cleared_apply (aeval (R := ℚ) (x n)) hdeg (P n) (Q n) (by
    simpa only [aeval_eq_eval] using hq)
  simp only [aeval_eq_eval] at he
  exact left_ne_zero_of_mul (he ▸ hc)

end Dominant

/-- The O(H) condition on the original tuple also implies the bound on
the image. Denominators may be treated in exactly the same way. -/
lemma eval_height (hh : Tendsto H l atTop)
    (hx : ∀ i, ∃ C, ∀ᶠ n in l, height (x n i) ≤ C * H n)
    {P : ι → MvPolynomial I ℚ} (hp : SmallPoly l H P) :
    ∃ C, ∀ᶠ n in l, height (eval (x n) (P n)) ≤ C * H n := by
  classical
  obtain ⟨D,hd⟩ := hp.degree
  choose c hc using hx
  let s := shape I D
  let w (d : I →₀ ℕ) : ℝ := 1 + ∑ i ∈ d.support, (d i : ℝ) * c i
  refine ⟨1 + ∑ d ∈ s, w d,?_⟩
  filter_upwards [hd,hh.eventually (eventually_gt_atTop 0),
    hh.eventually (eventually_ge_atTop (Real.log s.card)), eventually_all.mpr hc,
    (s.eventually_all).mpr fun d _ => (hp.coeff d).eventually (ge_mem_nhds one_pos)]
    with n hn hpos hlog hb hcoeff
  rw [← pack_eq (support_subset_shape hn),pack,map_sum,add_mul,one_mul,Finset.sum_mul]
  refine (height_sum_le ..).trans (add_le_add hlog (Finset.sum_le_sum ?_))
  intro d hd
  rw [eval_monomial,Finsupp.prod]
  refine (height_mul_le ..).trans ?_
  rw [show w d = 1 + _ from rfl,add_mul,Finset.sum_mul]
  refine add_le_add ((div_le_iff₀ hpos).mp (hcoeff _ hd)) ((height_prod_le ..).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [height_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)

theorem image_height (hh : Tendsto H l atTop)
    (hx : ∀ i, ∃ C, ∀ᶠ n in l, height (x n i) ≤ C * H n)
    {P Q : ι → J → MvPolynomial I ℚ}
    (hP : ∀ j, SmallPoly l H (fun n => P n j)) (hQ : ∀ j, SmallPoly l H (fun n => Q n j)) :
    ∀ j, ∃ C, ∀ᶠ n in l, height (eval (x n) (P n j) / eval (x n) (Q n j)) ≤ C * H n := by
  intro j
  obtain ⟨a,ha⟩ := eval_height hh hx (hP j)
  obtain ⟨b,hb⟩ := eval_height hh hx (hQ j)
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  rw [add_mul]
  exact (height_div_le ..).trans (add_le_add hn hn')

end VojtaGVF.Moving

end Moving

section CRTSelection
open Filter Topology
namespace VojtaGVF.CRT
open Sequences Relations

/-- In the application τ is the 0/1 label of a maximizing chart at p.
There is no compatibility condition on these choices between stages. -/
structure Request (J : Type) where
  S : Finset Nat.Primes
  τ : Nat.Primes → ℕ
  c : J → ℚ
  L : ℝ
  two_mem : two ∈ S
  binary : ∀ p, τ p ≤ 1
  nonneg : 0 ≤ L

variable {I J ι : Type} [Fintype J] {l : Filter ι} {u : Ultrafilter ι}
  {H : ι → ℝ} {η : ℝ} (R : ι → Request J)

def Limited (l : Filter ι) (H : ι → ℝ) :=
  ∃ C, ∀ᶠ n in l, budget (R n).S (R n).c (R n).L ≤ C * H n

lemma limited (hw : ∃ C, ∀ᶠ n in l, width (R n).S ≤ C * H n)
    (hc : ∀ j, ∃ C, ∀ᶠ n in l, height ((R n).c j) ≤ C * H n)
    (hL : ∃ C, ∀ᶠ n in l, (R n).L ≤ C * H n) : Limited R l H := by
  obtain ⟨B,hB⟩ := hw
  choose C hC using hc
  obtain ⟨D,hD⟩ := hL
  refine ⟨B + (∑ j, C j) + D,?_⟩
  filter_upwards [hB,eventually_all.mpr hC,hD] with n hw hc hL
  rw [add_mul,add_mul,Finset.sum_mul]
  exact add_le_add (add_le_add hw (Finset.sum_le_sum fun j _ => hc j)) hL

lemma boxes (hh : Tendsto H l atTop) (hη : 0 < η) :
    ∃ A : ι → Finset ℚ, (∀ n, Real.exp (η/2 * H n) ≤ (A n).card) ∧
    ∀ᶠ n in l, ∀ t ∈ A n, Fits (R n).S (R n).τ (R n).c (R n).L (η * H n) t := by
  choose A hA hf using fun n => candidates (R n).two_mem (R n).binary (R n).c (R n).nonneg
    (le_max_left (Real.log 4) (η * H n))
  refine ⟨A,fun n => le_trans (Real.exp_le_exp.mpr ?_) (hA n),?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  filter_upwards [(hh.const_mul_atTop hη).eventually (eventually_ge_atTop (Real.log 4))] with n hn
  simpa only [max_eq_right hn] using hf n

variable [Fintype I]

/-- Section 4. The CRT choice is transcendental over k(y), even when the
input parameters y are dependent. -/
theorem transcendental (y : I → Q u) (hh : Tendsto H u atTop) (hη : 0 < η)
    (hR : Limited R u H) :
    ∃ t : ι → ℚ, (∀ᶠ n in u, Fits (R n).S (R n).τ (R n).c (R n).L (η * H n) (t n)) ∧
      Ultrafield.mk (u := u) (F := fun _ => ℚ) t ∈ Ultrafield.bddHeight hh ∧
      Transcendental (IntermediateField.adjoin (k hh) (Set.range y))
        (Ultrafield.mk (u := u) (F := fun _ => ℚ) t) := by
  obtain ⟨A,hA,hf⟩ := boxes R hh hη
  obtain ⟨C,hC⟩ := hR
  have hs : ∀ᶠ n in u, ∀ t ∈ A n, height t ≤ (C+η) * H n := by
    filter_upwards [hf,hC] with n hn hb t ht
    rw [add_mul]
    exact (hn t ht).size.trans (add_le_add_left hb _)
  obtain ⟨t,ht,hb,hi⟩ := Avoid.transcendental y hh (half_pos hη) hA ⟨_,hs⟩
  exact ⟨t,hf.mono fun n hn => hn _ (ht n),hb,hi⟩

/-- Appendix C. The same selection for ordinary filters with the quantitative
finite-degree tests, with no algebraic independence hypothesis on a field of germs. -/
theorem sequential {X : ι → I → ℚ} (hh : Tendsto H l atTop) (hη : 0 < η)
    (hR : Limited R l H) (hx : DegreeTest l H X) :
    ∃ t : ι → ℚ, (∀ᶠ n in l, Fits (R n).S (R n).τ (R n).c (R n).L (η * H n) (t n)) ∧
      (∃ C, ∀ᶠ n in l, height (t n) ≤ C * H n) ∧
      DegreeTest l H (fun n (i : Option I) => i.elim (t n) (X n)) := by
  obtain ⟨A,hA,hf⟩ := boxes R hh hη
  have hn : ∀ n, (A n).Nonempty := fun n => Finset.card_pos.mp
    (Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hA n)))
  obtain ⟨t,ht,hi⟩ := Avoid.append hh hx (half_pos hη) hn (Eventually.of_forall hA)
  obtain ⟨C,hC⟩ := hR
  refine ⟨t,hf.mono fun n hn => hn _ (ht n),⟨C+η,?_⟩,hi⟩
  filter_upwards [hf,hC] with n hn hb
  rw [add_mul]
  exact (hn _ (ht n)).size.trans (add_le_add_left hb _)

end VojtaGVF.CRT

end CRTSelection

section Approximation
open Filter Topology
namespace VojtaGVF.CRT
open Marked Sequences

variable {J : Type} [Fintype J] {S : Finset Nat.Primes} {τ : Nat.Primes → ℕ}
  {c : J → ℚ} {L δ : ℝ} {t : ℚ}

/-- A normalized polynomial 1 + ∑ cⱼ z^(eⱼ+1). Use disjoint or repeated
indices in the coefficient family for the different charts. -/
structure Tail (J : Type) where
  terms : Finset J
  e : J → ℕ

def Tail.eval (P : Tail J) (c : J → ℚ) (z : ℚ) :=
  1 + ∑ j ∈ P.terms, c j * z ^ (P.e j + 1)

/-- A normalized numerator and denominator in the local parameter. -/
structure Ratio (J : Type) where
  num : Tail J
  den : Tail J

def Ratio.eval (P : Ratio J) (c : J → ℚ) (z : ℚ) :=
  P.num.eval c z / P.den.eval c z

lemma Fits.unit (h : Fits S τ c L δ t) {p} (hp : p ∈ S) (P : Tail J) :
    vp p (P.eval c (t - τ p)) = 1 := by
  classical
  let z := t - τ p
  have hna : IsNonarchimedean (vp p) := (primeEquiv.symm p).isNonarchimedean
  have hs (s : Finset J) : vp p (∑ j ∈ s, c j * z ^ (P.e j + 1)) < vp p 1 := by
    rw [map_one]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (hna _ _).trans_lt (max_lt ?_ ih)
      rw [map_mul,map_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one ((vp p).nonneg _) (h.close p hp).le
        (Nat.succ_ne_zero _)) ((vp p).nonneg (c j))).trans_lt (h.strict p hp j)
  exact (hna.add_eq_left_of_lt (map_neg_eq_map (vp p)) (hs P.terms)).trans (map_one _)

theorem Fits.finite (h : Fits S τ c L δ t) {p} (hp : p ∈ S) (P : Ratio J) :
    vp p (P.eval c (t - τ p)) = 1 := by
  rw [Ratio.eval,map_div₀,h.unit hp,h.unit hp,div_one]

def threshold (c : J → ℚ) :=
  Real.log (3 * (Fintype.card J + 1 : ℝ)) + ∑ j, height (c j)

lemma arch_cost (q : ℚ) : |(q:ℝ)| ≤ Real.exp (height q) := by
  rw [Relations.exp_height, Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
  refine le_trans ?_ (le_max_left _ _)
  rw [← Int.norm_cast_real,Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)

lemma Fits.arch (h : Fits S τ c L δ t) (hL : threshold c ≤ L) (P : Tail J) :
    (2:ℝ)/3 ≤ (P.eval c t⁻¹:ℝ) ∧ (P.eval c t⁻¹:ℝ) ≤ 4/3 := by
  let N : ℝ := Fintype.card J
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hd : 0 < 3 * (N+1) := by positivity
  have ht : (1:ℝ) < t := by exact_mod_cast h.gt
  have ht0 : (0:ℝ) < t := zero_lt_one.trans ht
  have hs : (3*(N+1)) * Real.exp (∑ j, height (c j)) ≤ t := by
    have hv := (Real.exp_lt_exp.mpr (hL.trans_lt h.large)).le
    rw [threshold,Real.exp_add, Real.exp_log hd, Real.exp_log ht0] at hv
    exact hv
  have hterm (j : J) : |(c j:ℝ) * (t:ℝ)⁻¹ ^ (P.e j+1)| ≤ (3 * (N+1))⁻¹ := by
    rw [abs_mul,abs_pow,abs_inv,abs_of_pos ht0]
    refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one (inv_nonneg.mpr ht0.le)
      (inv_lt_one_of_one_lt₀ ht).le (Nat.succ_ne_zero _)) (abs_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ ht0 hd,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left ((arch_cost _).trans (Real.exp_le_exp.mpr
      (Finset.single_le_sum (fun k _ => height_nonneg (c k)) (Finset.mem_univ j)))) hd.le).trans hs
  have hh := (Finset.abs_sum_le_sum_abs _ P.terms).trans (Finset.sum_le_sum (fun j _ => hterm j))
  rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv] at hh
  have hv := (abs_le.mp (hh.trans (show (P.terms.card:ℝ) / (3*(N+1)) ≤ 1/3 by
    rw [div_le_div_iff₀ hd (by norm_num)]
    have hcard : (P.terms.card:ℝ) ≤ N := Nat.cast_le.mpr P.terms.card_le_univ
    linarith)))
  simp only [Tail.eval,Rat.cast_add,Rat.cast_one,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv]
  constructor <;> linarith

theorem Fits.infinite (h : Fits S τ c L δ t) (hL : threshold c ≤ L) (P : Ratio J) :
    (1:ℝ)/2 ≤ (P.eval c t⁻¹ : ℝ) := by
  have hn := h.arch hL P.num
  have hd := h.arch hL P.den
  rw [Ratio.eval,Rat.cast_div,le_div_iff₀ (by linarith : (0:ℝ) < P.den.eval c t⁻¹)]
  linarith

abbrev Places := Option Nat.Primes

def sumLog (S : Finset Nat.Primes) (a : Places → ℚ) : ℝ :=
  Real.log |(a none:ℝ)| + ∑ p ∈ S, Real.log (vp p (a (some p)))

/-- At infinity use the local coordinate 1/t. At p use t − τ(p).
The last denominator is the new logarithmic differential in both cases. -/
def shifted (a : Places → ℚ) (P : Places → Ratio J) (c : J → ℚ)
    (b : ℕ) (τ : Nat.Primes → ℕ) (t : ℚ) : Places → ℚ
  | none => a none * (P none).eval c t⁻¹ / (t - b)
  | some p => a (some p) * (P (some p)).eval c (t - τ p) / (t - τ p)

/-- Final estimate on the original set S in the proof of Proposition 4.3.
The chosen chart and its normalized numerator and denominator may vary with p. -/
theorem Fits.comparison (h : Fits S τ c L δ t) (hL : threshold c ≤ L)
    (hτ : ∀ p, τ p ≤ 1) {b : ℕ} (hb : b ≤ 1) (P : Places → Ratio J)
    {a : Places → ℚ} (ha : a none ≠ 0) (hf : ∀ p ∈ S, a (some p) ≠ 0) :
    sumLog S a ≤ sumLog S (shifted a P c b τ t) + δ + Real.log 2 := by
  have he (p) (hp : p ∈ S) :
      Real.log (vp p (shifted a P c b τ t (some p))) =
      Real.log (vp p (a (some p))) - Real.log (vp p (t - τ p)) := by
    have hne : (t - τ p : ℚ) ≠ 0 := sub_ne_zero.mpr
      (((show (τ p:ℚ) ≤ 1 by exact_mod_cast hτ p).trans_lt h.gt).ne')
    rw [shifted,map_div₀,map_mul,h.finite hp,mul_one,
      Real.log_div ((vp p).pos (hf p hp)).ne' ((vp p).pos hne).ne']
  have ht : (1:ℝ) < t := by exact_mod_cast h.gt
  have hd : (0:ℝ) < (t:ℝ) - b := sub_pos.mpr
    ((show (b:ℝ) ≤ 1 by exact_mod_cast hb).trans_lt ht)
  have hR := h.infinite hL (P none)
  have hr : (0:ℝ) < (P none).eval c t⁻¹ := (by norm_num : (0:ℝ) < 1/2).trans_le hR
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hR
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h₁
  have h₂ := Real.log_le_log hd (sub_le_self _ (Nat.cast_nonneg b))
  have ha' : (0:ℝ) < |(a none:ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  unfold sumLog
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib,shifted,
    Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,abs_div,abs_mul,abs_of_pos hd,
    abs_of_pos hr,Real.log_div (mul_pos ha' hr).ne' hd.ne',Real.log_mul ha'.ne' hr.ne']
  linarith [h.loss]

theorem switching {ι I : Type} [Fintype I] {u : Ultrafilter ι} {H : ι → ℝ}
    (R : ι → Request J) (x : I → Q u) (hh : Tendsto H u atTop) {η : ℝ} (hη : 0 < η)
    (hR : Limited R u H) (hL : ∀ᶠ n in u, threshold (R n).c ≤ (R n).L) :
    ∃ t : ι → ℚ, Ultrafield.mk (u := u) (F := fun _ => ℚ) t ∈ Ultrafield.bddHeight hh ∧
      Transcendental (IntermediateField.adjoin (k hh) (Set.range x))
        (Ultrafield.mk (u := u) (F := fun _ => ℚ) t) ∧
      ∀ᶠ n in u, (∃ i : ℕ, t n = i) ∧ 1 < t n ∧
        ∀ (a : Places → ℚ) (P : Places → Ratio J) (b : ℕ), b ≤ 1 → a none ≠ 0 →
          (∀ p ∈ (R n).S, a (some p) ≠ 0) →
          sumLog (R n).S a ≤ sumLog (R n).S
            (shifted a P (R n).c b (R n).τ (t n)) + η * H n + Real.log 2 := by
  obtain ⟨t,hf,hb,hi⟩ := transcendental R x hh hη hR
  refine ⟨t,hb,hi,?_⟩
  filter_upwards [hf,hL] with n h hn
  exact ⟨h.integral,h.gt,fun _ P _ b => h.comparison hn (R n).binary b P⟩

end VojtaGVF.CRT

end Approximation
