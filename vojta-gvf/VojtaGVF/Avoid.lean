module

public import VojtaGVF.Independence
public import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
open Filter Topology MvPolynomial

namespace VojtaGVF.Avoid

section Avoid
open scoped NNRat
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open Relations Sequences IntermediateField

variable {m : ℕ} {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}

/-- A small-degree nonzero polynomial cannot cover the entire grid. -/
theorem grid {p : MvPolynomial (Fin m) ℚ} (hp : p ≠ 0)
    {A : Finset ℚ} (hd : p.totalDegree < A.card) :
    ∃ x : Fin m → ℚ, (∀ i, x i ∈ A) ∧ eval x p ≠ 0 := by
  by_contra h
  push Not at h
  have hz := schwartz_zippel_totalDegree hp A
  have he : {x ∈ Fintype.piFinset (fun _ : Fin m => A) | eval x p = 0} =
      Fintype.piFinset (fun _ : Fin m => A) :=
    Finset.filter_true_of_mem (fun _ hmem => h _ (Fintype.mem_piFinset.mp hmem))
  have hA : 0 < (A.card : ℚ≥0) := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  rw [he,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,
    div_self (pow_ne_zero _ hA.ne'),one_le_div hA] at hz
  exact hd.not_ge (by exact_mod_cast hz)

/-- All polynomials in a fixed coefficient box, with a bound independent
of the evaluation point. -/
theorem box (I : Type) [Fintype I] (D : ℕ) (b : ℝ) :
    ∃ S : Finset (MvPolynomial I ℤ),
      (∀ p, p ∈ S ↔ p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ m, ‖p.coeff m‖ < Real.exp b) ∧
      S.card ≤ (2 * ⌊Real.exp b⌋₊ + 1) ^ (shape I D).card := by
  classical
  let s := shape I D
  let L := ⌊Real.exp b⌋₊
  let B := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let T := {p : MvPolynomial I ℤ | p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ m, ‖p.coeff m‖ < Real.exp b}
  have hmem (p : T) (d) : p.val.coeff d ∈ B := by
    have h : (p.val.coeff d).natAbs ≤ L := Nat.le_floor (by
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs, ← Real.norm_eq_abs,
        Int.norm_cast_real]
      exact (p.property.2.2 d).le)
    rw [Finset.mem_Icc]
    omega
  let f (p : T) (d : s) : B := ⟨p.val.coeff d, hmem p d⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    ext d
    by_cases hd : d ∈ s
    · exact congrArg Subtype.val (congrFun h ⟨d,hd⟩)
    rw [notMem_support_iff.mp (fun h => hd (support_subset_shape p.prop.2.1 h)),
      notMem_support_iff.mp (fun h => hd (support_subset_shape q.prop.2.1 h))]
  let := Fintype.ofInjective f hf
  have hB : B.card = 2 * L + 1 := by unfold B; rw [Int.card_Icc]; omega
  refine ⟨T.toFinset, fun p => Set.mem_toFinset, ?_⟩
  rw [Set.toFinset_card]
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,hB]

/-- A single obstruction polynomial for all coefficients in an integer box. -/
theorem obstruction (m D : ℕ) (b : ℝ) :
    ∃ p : MvPolynomial (Fin m) ℚ, p ≠ 0 ∧
      p.totalDegree ≤ (2 * ⌊Real.exp b⌋₊ + 1) ^ (shape (Fin m) D).card * D ∧
      ∀ x, eval x p ≠ 0 → NoRelation D b x := by
  classical
  obtain ⟨S,hS,hc⟩ := box (Fin m) D b
  let ι := Int.castRingHom ℚ
  let f := MvPolynomial.map (σ := Fin m) ι
  refine ⟨∏ p ∈ S, f p, Finset.prod_ne_zero_iff.mpr fun p hp =>
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr
      ((hS p).mp hp).1, ?_, ?_⟩
  · have hdeg (p : MvPolynomial (Fin m) ℤ) : (f p).totalDegree ≤ p.totalDegree :=
      Finset.sup_mono (support_map_subset ..)
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum
      (g := fun _ => D) fun p hp => (hdeg p).trans ((hS p).mp hp).2.1).trans ?_)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  · intro x he p hp hd hb
    rw [map_prod] at he
    rw [eval₂_eq_eval_map]
    exact Finset.prod_ne_zero_iff.mp he p ((hS p).mpr ⟨hp,hd,hb⟩)

/-- Diagonal choice for an arbitrary index filter with an unbounded real
scale. Works also for finite sets whose cardinalities vary irregularly. -/
theorem diagonal {u : Filter ι} {α : Type} (hh : Tendsto H u atTop) (S : ι → Set α)
    (hne : ∀ n, (S n).Nonempty) (P : ι → ℕ → α → Prop)
    (h : ∀ d, ∀ᶠ n in u, ∃ x ∈ S n, ∀ j < d, P n j x) :
    ∃ x : ι → α, (∀ n, x n ∈ S n) ∧ ∀ j, ∀ᶠ n in u, P n j (x n) := by
  classical
  let good (n : ι) d := ∃ x ∈ S n, ∀ j < d, P n j x
  let d n := Nat.findGreatest (good n) ⌊H n⌋₊
  have hg (n) : good n (d n) := by
    obtain ⟨x,hx⟩ := hne n
    exact Nat.findGreatest_spec (Nat.zero_le _) (show good n 0 from ⟨x,hx,by simp⟩)
  unfold good at hg
  choose x hx hp using hg
  refine ⟨x,hx,fun j => ?_⟩
  filter_upwards [h (j+1),(tendsto_nat_floor_atTop.comp hh).eventually
    (eventually_ge_atTop (j+1))] with n hn hle
  exact hp n j (Nat.le_findGreatest (P := good n) hle hn)

def rate (η : ℝ) (N : ℕ) := η / 2 / ((N : ℝ) + 1)

lemma rate_pos {η : ℝ} (hη : 0 < η) (N : ℕ) : 0 < rate η N := by
  unfold rate
  positivity

lemma growth (N D : ℕ) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    (↑((2 * ⌊Real.exp (rate η N * t)⌋₊ + 1) ^ N * D) : ℝ) ≤
      (3^N * D) * Real.exp (η/2*t) := by
  have hr := rate_pos hη N
  have he : (N : ℝ) * rate η N ≤ η / 2 := by
    have ha : (↑N + 1 : ℝ) * rate η N = η / 2 := mul_div_cancel₀ _ (by positivity)
    linarith
  have hb : 2 * (⌊Real.exp (rate η N * t)⌋₊ : ℝ) + 1 ≤ 3 * Real.exp (rate η N * t) := by
    linarith [Nat.floor_le (Real.exp_pos (rate η N * t)).le, Real.one_le_exp (mul_nonneg hr.le ht)]
  push_cast
  rw [mul_right_comm (3 ^ N : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hb N).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (N : ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he ht)) (by positivity)

variable {η : ℝ} {A : ι → Finset ℚ}

/-- Independent choices can be made from the same exponentially large set
in any prescribed finite dimension. -/
theorem independent (m : ℕ) (hh : Tendsto H u atTop) (hη : 0 < η)
    (ha : ∀ n, Real.exp (η * H n) ≤ (A n).card) :
    ∃ X : ι → Fin m → ℚ, (∀ n i, X n i ∈ A n) ∧ AlgebraicIndependent (k hh) (values u X) := by
  classical
  let N D := (shape (Fin m) D).card
  let c (D : ℕ) : ℝ := 3 ^ N D * D
  let b (n : ι) (D : ℕ) := rate η (N D) * H n
  choose p hn hd hp using fun n D => obstruction m D (b n D)
  let S (n : ι) := {x : Fin m → ℚ | ∀ i, x i ∈ A n}
  have hne (n) : (S n).Nonempty := by
    have hpos := (Real.exp_pos _).trans_le (ha n)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨fun _ => x,fun _ => hx⟩
  have ht := Real.tendsto_exp_atTop.comp (hh.const_mul_atTop (half_pos hη))
  have h (d : ℕ) : ∀ᶠ n in u, ∃ x ∈ S n, ∀ D < d, NoRelation D (b n D) x := by
    let s := Finset.range d
    filter_upwards [ht.eventually (eventually_gt_atTop (∑ D ∈ s, c D)),
      hh.eventually (eventually_ge_atTop 0)] with n he hnn
    let q := ∏ D ∈ s, p n D
    have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun D _ => hn n D)
    have hl : (q.totalDegree : ℝ) < Real.exp (η * H n) := by
      calc
        _ ≤ ↑(∑ D ∈ s, (p n D).totalDegree) := Nat.cast_le.mpr (totalDegree_finsetProd s (p n))
        _ ≤ (∑ D ∈ s, c D) * Real.exp (η/2 * H n) := by
          rw [Nat.cast_sum,Finset.sum_mul]
          exact Finset.sum_le_sum (fun D _ => (Nat.cast_le.mpr (hd n D)).trans
            (growth (N D) D hη hnn))
        _ < Real.exp (η/2 * H n) * Real.exp (η/2 * H n) :=
          mul_lt_mul_of_pos_right he (Real.exp_pos _)
        _ = _ := by rw [← Real.exp_add, ← add_mul, add_halves]
    obtain ⟨x,hx,hp'⟩ := grid hq (Nat.cast_lt.mp (hl.trans_le (ha n)))
    refine ⟨x,hx,fun D hD => hp n D x ?_⟩
    unfold q at hp'
    rw [map_prod] at hp'
    exact Finset.prod_ne_zero_iff.mp hp' D (Finset.mem_range.mpr hD)
  obtain ⟨X,hX,hrel⟩ := diagonal hh S hne (fun n D x => NoRelation D (b n D) x) h
  exact ⟨X,hX,independent_of_test hh (fun D _ => ⟨_,rate_pos hη (N D),hrel D⟩)⟩

/-- From one more independent element than there are parameters, select
one transcendental over the field generated by the parameters. -/
lemma exchange {F E I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]
    (y : I → E) {x : Fin (Fintype.card I + 1) → E} (hx : AlgebraicIndependent F x) :
    ∃ i, Transcendental (adjoin F (Set.range y)) (x i) := by
  by_contra hn
  have ht (i) : x i ∈ (adjoin F (Set.range y)).acl :=
    mem_acl.mpr (of_not_not (fun h => hn ⟨i,h⟩))
  let K : IntermediateField F E := ⊥
  let L := adjoin F (Set.range y)
  have h : Cardinal.mk (Fin (Fintype.card I + 1)) ≤ K.relDegree L :=
    mk_le_relDegree (ai_bot.mpr hx) (fun i => by rw [bot_sup_eq]; exact ht i)
  have h' := relDegree_adjoinSet_le K y
  rw [adjoinSet_eq,show K = ⊥ from rfl,bot_sup_eq] at h'
  have hc := h.trans h'
  rw [Cardinal.mk_fin,Cardinal.mk_fintype] at hc
  exact Nat.not_succ_le_self _ (by exact_mod_cast hc)

/-- The selection lemma of §3 without a saturation principle. Even
parameters of arbitrary height are allowed. -/
theorem transcendental {I : Type} [Fintype I] (y : I → Q u)
    (hh : Tendsto H u atTop) (hη : 0 < η)
    (ha : ∀ n, Real.exp (η * H n) ≤ (A n).card)
    (hb : ∃ C, ∀ᶠ n in u, ∀ a ∈ A n, height a ≤ C * H n) :
    ∃ t : ι → ℚ, (∀ n, t n ∈ A n) ∧
      Ultrafield.mk (u := u) (F := fun _ => ℚ) t ∈ Ultrafield.bddHeight hh ∧
      Transcendental (adjoin (k hh) (Set.range y)) (Ultrafield.mk (u := u) (F := fun _ => ℚ) t) := by
  obtain ⟨X,hX,hind⟩ := independent (Fintype.card I + 1) hh hη ha
  obtain ⟨i,hi⟩ := exchange y hind
  obtain ⟨C,hC⟩ := hb
  exact ⟨fun n => X n i,fun n => hX n i,
    Ultrafield.mk_mem_bddHeight.mpr ⟨C,hC.mono fun n hn => hn _ (hX n i)⟩,hi⟩

end Avoid

section Append
open Relations
variable {I ι : Type} {H : ι → ℝ} {l : Filter ι}

/-- Regard the new variable as univariate and specialize exactly the old
ones. No bound for the degree of a composed germ is assumed. -/
private def specialize (x : I → ℚ) (p : MvPolynomial (Option I) ℤ) : Polynomial ℚ :=
  ((optionEquivLeft ℤ I p).map (eval₂Hom (Int.castRingHom ℚ) x))

private lemma specialize_eval (x : I → ℚ) (p : MvPolynomial (Option I) ℤ) (t : ℚ) :
    eval₂ (Int.castRingHom ℚ) (fun i : Option I => i.elim t x) p =
      Polynomial.eval t (specialize x p) := by
  rw [eval₂_eq_eval_map,optionEquivLeft_elim_eval]
  congr 1
  ext m
  rw [Polynomial.coeff_map,specialize,Polynomial.coeff_map]
  have he : (optionEquivLeft ℚ I (MvPolynomial.map (Int.castRingHom ℚ) p)).coeff m =
      MvPolynomial.map (Int.castRingHom ℚ) ((optionEquivLeft ℤ I p).coeff m) := by
    ext d
    rw [optionEquivLeft_coeff_coeff,coeff_map,coeff_map,optionEquivLeft_coeff_coeff]
  rw [he,eval_map]
  rfl

private lemma specialize_ne {D : ℕ} {B : ℝ} {x : I → ℚ} (hx : NoRelation D B x)
    {p : MvPolynomial (Option I) ℤ} (hp : p ≠ 0) (hd : p.totalDegree ≤ D)
    (hb : ∀ m, ‖p.coeff m‖ < Real.exp B) : specialize x p ≠ 0 := by
  intro he
  apply hp
  apply (optionEquivLeft ℤ I).injective
  rw [map_zero]
  apply Polynomial.ext
  intro m
  rw [Polynomial.coeff_zero]
  by_contra hn
  have h' := congrArg (fun q : Polynomial ℚ => q.coeff m) he
  simp only [specialize,Polynomial.coeff_map,Polynomial.coeff_zero] at h'
  exact hx _ hn ((totalDegree_coeff_optionEquivLeft_le ℤ I p m).trans hd)
    (fun d => by rw [optionEquivLeft_coeff_coeff]; exact hb _) h'

variable [Fintype I]

/-- An explicit bound for the excluded candidates, given independence
of the old coordinates at the same scale and degree. -/
theorem excluded {D : ℕ} {B : ℝ} {x : I → ℚ} (hx : NoRelation D B x) :
    ∃ T : Finset ℚ, T.card ≤ (2 * ⌊Real.exp B⌋₊ + 1) ^ (shape (Option I) D).card * D ∧
      ∀ t ∉ T, NoRelation D B (fun i : Option I => i.elim t x) := by
  obtain ⟨S,hS,hc⟩ := box (Option I) D B
  let bad p := (specialize x p).roots.toFinset
  have hd (p) (hp : p ∈ S) : (bad p).card ≤ D := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree ..).trans ((hS p).mp hp).2.1
  refine ⟨S.biUnion bad,Finset.card_biUnion_le.trans ((Finset.sum_le_sum hd).trans ?_),?_⟩
  · rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  intro t ht p hp hdeg hb he
  rw [specialize_eval] at he
  exact ht (Finset.mem_biUnion.mpr ⟨p,(hS p).mpr ⟨hp,hdeg,hb⟩,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (specialize_ne hx hp hdeg hb)).mpr he)⟩)

/-- Appendix C, preservation (ii), for an ordinary sequence or any filter.
The choice is simultaneous for all fixed degrees and is made only once. -/
theorem append {X : ι → I → ℚ} (hh : Tendsto H l atTop) (hx : DegreeTest l H X)
    {η : ℝ} (hη : 0 < η) {A : ι → Finset ℚ} (hne : ∀ n, (A n).Nonempty)
    (ha : ∀ᶠ n in l, Real.exp (η * H n) ≤ (A n).card) :
    ∃ t : ι → ℚ, (∀ n, t n ∈ A n) ∧
      DegreeTest l H (fun n (i : Option I) => i.elim (t n) (X n)) := by
  classical
  choose δ hδ htest using fun D => hx (D+1) (Nat.succ_pos D)
  let N D := (shape (Option I) D).card
  let c (D : ℕ) : ℝ := 3 ^ N D * D
  let b D := min (δ D) (rate η (N D))
  let P n D (t : ℚ) := NoRelation D (b D * H n) (fun i : Option I => i.elim t (X n))
  have one (D : ℕ) : ∀ᶠ n in l, ∃ T : Finset ℚ, (T.card : ℝ) ≤ c D * Real.exp (η/2*H n)
      ∧ ∀ t ∉ T, P n D t := by
    filter_upwards [htest D, hh.eventually (eventually_ge_atTop 0)] with n hn hp
    obtain ⟨T,hT,he⟩ := excluded (hn.weaken (Nat.le_succ D)
      (mul_le_mul_of_nonneg_right (min_le_left _ (rate η (N D))) hp))
    refine ⟨T,(Nat.cast_le.mpr hT).trans ((Nat.cast_le.mpr ?_).trans (growth (N D) D hη hp)),he⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.floor_mono (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (min_le_right ..) hp)))) _) _)
  have ht := Real.tendsto_exp_atTop.comp (hh.const_mul_atTop (half_pos hη))
  have all (d : ℕ) : ∀ᶠ n in l, ∃ t ∈ A n, ∀ D < d, P n D t := by
    let s := Finset.range d
    filter_upwards [ha, ht.eventually (eventually_gt_atTop (∑ D ∈ s, c D)),
      (eventually_all_finset s).mpr (fun D _ => one D)] with n ha' he h
    choose! T hT hrel using h
    have hsmall : ((s.biUnion T).card : ℝ) < (A n).card := by
      refine LT.lt.trans_le ?_ ha'
      calc
        _ ≤ ↑(∑ D ∈ s, (T D).card) := Nat.cast_le.mpr Finset.card_biUnion_le
        _ ≤ (∑ D ∈ s, c D) * Real.exp (η/2*H n) := by
          rw [Nat.cast_sum,Finset.sum_mul]
          exact Finset.sum_le_sum hT
        _ < Real.exp (η/2 * H n) * Real.exp (η/2 * H n) :=
          mul_lt_mul_of_pos_right he (Real.exp_pos _)
        _ = _ := by rw [← Real.exp_add, ← add_mul, add_halves]
    obtain ⟨t,ht',ht''⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hsmall)
    refine ⟨t,ht',fun D hD => hrel D (Finset.mem_range.mpr hD) t fun hm => ?_⟩
    exact ht'' (Finset.mem_biUnion.mpr ⟨D,Finset.mem_range.mpr hD,hm⟩)
  obtain ⟨t,ht',hrel⟩ := diagonal hh (fun n => (A n : Set ℚ))
    (fun n => Finset.coe_nonempty.mpr (hne n)) P all
  exact ⟨t,ht',fun D _ => ⟨b D,lt_min (hδ D) (rate_pos hη _),hrel D⟩⟩

end Append

end VojtaGVF.Avoid
