module

public import VojtaGVF.Global
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.NumberTheory.Height.NumberField
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

@[expose] public section
noncomputable section
open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Relations
open Sequences

section Relations
variable {ι I B : Type} {u : Ultrafilter ι} {H : ι → ℝ}

/-- An integer polynomial of bounded total degree and all coefficients
strictly smaller than exp(B) cannot vanish. For B > 0 this says b_D ≥ B,
with the strict boundary at the correct end. -/
def NoRelation (D : ℕ) (B : ℝ) (x : I → ℚ) :=
  ∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ D → (∀ m, ‖p.coeff m‖ < Real.exp B) →
    eval₂ (Int.castRingHom ℚ) x p ≠ 0

theorem exp_height (q : ℚ) :
    Real.exp (height q) = max ‖q.num‖ (q.den : ℝ) := by
  rw [height_eq, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Real.exp_log, Nat.cast_max]
  · congr 1
    rw [← Int.norm_cast_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  · exact_mod_cast lt_of_lt_of_le q.den_pos (le_max_right ..)

lemma clear_denominators (s : Finset B) (c : B → ℚ) :
    ∃ (D : ℚ) (z : B → ℤ), D ≠ 0 ∧
      ∀ i ∈ s, (z i : ℚ) = D * c i ∧ ‖z i‖ ≤ Real.exp (∑ j ∈ s, height (c j)) := by
  classical
  refine ⟨∏ i ∈ s, ((c i).den : ℚ),
    fun i => (c i).num * ∏ j ∈ s.erase i, ((c j).den : ℤ),
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (c i).den_ne_zero, ?_⟩
  intro i hi
  constructor
  · simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [← s.mul_prod_erase (fun j => ((c j).den : ℚ)) hi, mul_comm _ (c i),
      ← mul_assoc, Rat.mul_den_eq_num]
  · rw [norm_mul, norm_prod, Real.exp_sum,
      ← s.mul_prod_erase (fun j => Real.exp (height (c j))) hi]
    refine mul_le_mul (by rw [exp_height]; exact le_max_left ..) ?_ (by positivity)
      (Real.exp_pos _).le
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [exp_height, ← Int.norm_cast_real, Int.cast_natCast, Real.norm_natCast]
    exact le_max_right ..

/-- A family in a fixed finite set of monomials is all that the
specialization argument uses. -/
def pack {A : Type} [CommSemiring A] (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → A) :=
  ∑ d ∈ s, monomial d (c d)

section
variable {A : Type} [CommSemiring A] {s : Finset (I →₀ ℕ)} {c : (I →₀ ℕ) → A}

lemma pack_coeff [DecidableEq I] (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → A) (d : I →₀ ℕ) :
    (pack s c).coeff d = if d ∈ s then c d else 0 := by
  simp only [pack, MvPolynomial.coeff_sum, coeff_monomial, Finset.sum_ite_eq']

lemma pack_eq {p : MvPolynomial I A} (h : p.support ⊆ s) :
    pack s p.coeff = p := by
  classical
  ext d
  rw [pack_coeff]
  split
  · rfl
  next hn => exact (notMem_support_iff.mp (fun hm => hn (h hm))).symm

lemma pack_degree {D : ℕ} (h : ∀ d ∈ s, (d.sum fun _ e => e) ≤ D) :
    (pack s c).totalDegree ≤ D := by
  classical
  refine Finset.sup_le fun d hd => h d ?_
  by_contra hn
  exact mem_support_iff.mp hd (by rw [pack_coeff, ite_eq_right hn])

lemma pack_map {K : Type} [CommSemiring K] (f : A →+* K)
    (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → A) :
    MvPolynomial.map f (pack s c) = pack s (fun d => f (c d)) := by
  simp only [pack, map_sum, map_monomial]

end

lemma pack_map_eval {K R : Type} [CommRing K] [CommRing R] (ρ : (ι → K) →+* R)
    (x : ι → I → K) (s : Finset (I →₀ ℕ)) (c : ι → (I →₀ ℕ) → K) :
    ρ (fun n => eval (x n) (pack s (c n))) =
      eval (fun j => ρ (fun n => x n j)) (pack s (fun d => ρ (fun n => c n d))) := by
  simp only [pack, map_sum, eval_monomial, Finsupp.prod]
  let f d : ι → K := (fun n => c n d) *
    ∏ i ∈ d.support, (fun n => x n i) ^ d i
  have he : (fun n => ∑ d ∈ s, c n d * ∏ i ∈ d.support, x n i ^ d i) = ∑ d ∈ s, f d := by
    ext n
    simp only [f,Finset.sum_apply, Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
  rw [he]
  simp only [map_sum, f, map_mul, map_prod, map_pow]

lemma pack_commutes {K : Type} [CommRing K] (u : Ultrafilter ι)
    (x : ι → I → K) (s : Finset (I →₀ ℕ)) (c : ι → (I →₀ ℕ) → K) :
    Ultrafield.mk (u := u) (F := fun _ => K) (fun n => eval (x n) (pack s (c n))) =
      eval (fun j => Ultrafield.mk (fun n => x n j))
        (pack s (fun d => Ultrafield.mk (fun n => c n d))) :=
  pack_map_eval Ultrafield.mk x s c

lemma pack_eval (u : Ultrafilter ι) (x : ι → I → ℚ) (s : Finset (I →₀ ℕ))
    (c : ι → (I →₀ ℕ) → ℚ) :
    Ultrafield.mk (fun n => eval (x n) (pack s (c n))) =
      eval (values u x) (pack s (fun d => Ultrafield.mk (fun n => c n d))) :=
  pack_commutes u x s c

theorem NoRelation.rational {D : ℕ} {b : ℝ} {x : I → ℚ} (h : NoRelation D b x)
    {s : Finset (I →₀ ℕ)} (hd : ∀ d ∈ s, (d.sum fun _ e => e) ≤ D)
    {c : (I →₀ ℕ) → ℚ} (hc : ∑ d ∈ s, height (c d) < b) (hn : ∃ d ∈ s, c d ≠ 0) :
    eval x (pack s c) ≠ 0 := by
  classical
  obtain ⟨q,z,hq,hz⟩ := clear_denominators s c
  have hp : pack s z ≠ 0 := by
    obtain ⟨d,hd',hdc⟩ := hn
    intro he
    have h0 := congrArg (fun p : MvPolynomial I ℤ => p.coeff d) he
    simp [pack_coeff,hd'] at h0
    exact (mul_ne_zero hq hdc) (by rw [← (hz d hd').1, h0, Int.cast_zero])
  have hb (d) : ‖(pack s z).coeff d‖ < Real.exp b := by
    rw [pack_coeff]
    split
    next hmem => exact ((hz d hmem).2).trans_lt (Real.exp_lt_exp.mpr hc)
    · rw [norm_zero]; exact Real.exp_pos _
  have he : MvPolynomial.map (Int.castRingHom ℚ) (pack s z) = C q * pack s c := by
    rw [pack_map, pack, pack, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd' => by
      rw [C_mul_monomial]
      exact congrArg (monomial d) (hz d hd').1
  intro hv
  apply h _ hp (pack_degree hd) hb
  rw [eval₂_eq_eval_map, he, map_mul, hv, mul_zero]

lemma NoRelation.weaken {x : I → ℚ} {D d : ℕ} {r b : ℝ} (h : NoRelation D b x)
    (hd : d ≤ D) (hr : r ≤ b) : NoRelation d r x :=
  fun p hp hdeg hc => h p hp (hdeg.trans hd)
    (fun m => (hc m).trans_le (Real.exp_le_exp.mpr hr))

/-- Common quantitative form of the independence test at the stages. -/
def DegreeTest (u : Filter ι) (H : ι → ℝ) (X : ι → I → ℚ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in u, NoRelation D (δ * H n) (X n)

theorem independent_of_test {X : ι → I → ℚ} (hh : Tendsto H u atTop) (h : DegreeTest u H X) :
    AlgebraicIndependent (k hh) (values u X) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hn
  obtain ⟨δ,hδ,hD⟩ := h (max 1 p.totalDegree) (le_max_left ..)
  let c (n : ι) (e : I →₀ ℕ) := (p.coeff e).val.rep n
  have hsmall (e) : Tendsto (fun n => height (c n e) / H n) u (𝓝 0) := (p.coeff e).2
  have hl := tendsto_finsetSum p.support (fun e _ => hsmall e)
  simp only [← Finset.sum_div, Finset.sum_const_zero] at hl
  have hne : ∀ᶠ n in u, c n d ≠ 0 := Ultrafield.mk_ne_zero.mp (by
    change Ultrafield.mk (p.coeff d).val.rep ≠ 0
    rw [Ultrafield.mk_rep]
    exact (map_ne_zero (k hh).subtype).mpr (mem_support_iff.mp hd))
  have he : Ultrafield.mk (u := u) (F := fun _ => ℚ)
      (fun n => eval (X n) (pack p.support (c n))) = 0 := by
    rw [pack_eval]
    have heq : pack p.support (fun e => Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => c n e)) =
        MvPolynomial.map (algebraMap (k hh) (Q u)) p := by
      conv_rhs => rw [p.as_sum]
      simp only [pack,c,Ultrafield.mk_rep,map_sum,map_monomial]
      rfl
    rw [heq,eval_map]
    exact hp
  obtain ⟨n,hn⟩ := (hD.and (hne.and ((Ultrafield.mk_eq_zero.mp he).and
    ((hl.eventually (gt_mem_nhds hδ)).and (hh.eventually (eventually_gt_atTop 0)))))).exists
  rcases hn with ⟨hD',hnd,hv,hb,hH⟩
  exact hD'.rational (fun _ he => (le_totalDegree he).trans (le_max_right ..))
    ((div_lt_iff₀ hH).mp hb) ⟨d,hd,hnd⟩ hv

end Relations

section Independence
variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ}

section Shape
variable (I) [Fintype I] (D : ℕ)

theorem finiteShape : {d : I →₀ ℕ | (d.sum fun _ e => e) ≤ D}.Finite := by
  let S := {d : I →₀ ℕ | (d.sum fun _ e => e) ≤ D}
  have hb (d : S) (i : I) : d.val i ≤ D := by
    have h := d.prop
    change d.val.sum (fun _ e => e) ≤ D at h
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact (Finset.single_le_sum (f := fun i => d.val i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h
  refine Finite.of_injective (fun d : S => fun i : I =>
    (⟨d.val i, Nat.lt_succ_of_le (hb d i)⟩ : Fin (D+1))) ?_
  exact fun a b h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

def shape := (finiteShape I D).toFinset

lemma mem_shape (d : I →₀ ℕ) :
    d ∈ shape I D ↔ (d.sum fun _ e => e) ≤ D := Set.Finite.mem_toFinset _

end Shape

theorem support_subset_shape [Fintype I] {A : Type} [CommSemiring A] {p : MvPolynomial I A}
    {D : ℕ} (h : p.totalDegree ≤ D) : p.support ⊆ shape I D :=
  fun _ hd => (mem_shape ..).mpr ((le_totalDegree hd).trans h)

private def peak (p : MvPolynomial I ℤ) : ℕ :=
  p.support.sup (fun d => (p.coeff d).natAbs)

private lemma peak_lt (p : MvPolynomial I ℤ) (b : ℝ) :
    (peak p : ℝ) < Real.exp b ↔ ∀ d, ‖p.coeff d‖ < Real.exp b := by
  have hc (z : ℤ) : (z.natAbs : ℝ) = ‖z‖ := by
    rw [← Int.norm_cast_real,Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,Int.cast_natCast]
  constructor
  · intro h d
    by_cases hd : d ∈ p.support
    · rw [← hc]
      exact (Nat.cast_le.mpr (Finset.le_sup (f := fun d => (p.coeff d).natAbs) hd)).trans_lt h
    · rw [notMem_support_iff.mp hd,norm_zero]
      exact Real.exp_pos _
  · intro h
    by_cases he : p.support.Nonempty
    · obtain ⟨d,_,hd⟩ := Finset.exists_mem_eq_sup p.support he (fun d => (p.coeff d).natAbs)
      rw [peak,hd,hc]
      exact h d
    · simp [peak, Finset.not_nonempty_iff_eq_empty.mp he, Real.exp_pos]

/-- A single choice per stage, independent of the threshold b. -/
private lemma minimizing (D : ℕ) (x : I → ℚ) :
    ∃ p : MvPolynomial I ℤ, ∀ b : ℝ, ¬NoRelation D b x →
      p ≠ 0 ∧ p.totalDegree ≤ D ∧ eval₂ (Int.castRingHom ℚ) x p = 0 ∧
        ∀ d, ‖p.coeff d‖ < Real.exp b := by
  classical
  let van (p : MvPolynomial I ℤ) := p ≠ 0 ∧ p.totalDegree ≤ D ∧ eval₂ (Int.castRingHom ℚ) x p = 0
  have pick (b : ℝ) (h : ¬NoRelation D b x) : ∃ p, van p ∧ (peak p : ℝ) < Real.exp b := by
    unfold NoRelation at h
    push Not at h
    obtain ⟨p,hp,hd,hb,hv⟩ := h
    exact ⟨p,⟨hp,hd,hv⟩,(peak_lt p b).mpr hb⟩
  by_cases he : ∃ n, ∃ p, van p ∧ peak p = n
  · obtain ⟨p,hp,heq⟩ := Nat.find_spec he
    refine ⟨p, fun b hb => ⟨hp.1,hp.2.1,hp.2.2,(peak_lt p b).mp ?_⟩⟩
    obtain ⟨q,hq,hq'⟩ := pick b hb
    rw [heq]
    exact (Nat.cast_le.mpr (Nat.find_min' he ⟨q,hq,rfl⟩)).trans_lt hq'
  · refine ⟨0, fun b hb => ?_⟩
    obtain ⟨q,hq,_⟩ := pick b hb
    exact (he ⟨_,q,hq,rfl⟩).elim

/-- A failed lower bound gives a finer nontrivial filter on which one
fixed degree has equations with arbitrarily small normalized coefficients. -/
theorem failure_filter {l : Filter ι} {X : ι → I → ℚ} {D : ℕ} (hh : Tendsto H l atTop)
    (he : ¬∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, NoRelation D (δ * H n) (X n)) :
    ∃ m : Filter ι, m.NeBot ∧ m ≤ l ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in m, ¬NoRelation D (δ * H n) (X n) := by
  let R := {δ : ℝ // 0 < δ}
  let S (δ : R) := {n | 0 ≤ H n ∧ ¬ NoRelation D (δ.val * H n) (X n)}
  let f (δ : R) := l ⊓ 𝓟 (S δ)
  have hne (δ : R) : (f δ).NeBot := by
    have hbad : ∃ᶠ n in l, ¬ NoRelation D (δ.val * H n) (X n) := by
      rw [← not_eventually]
      exact fun ht => he ⟨δ.val,δ.prop,ht⟩
    exact frequently_iff_neBot.mp ((hh.eventually (eventually_ge_atTop 0)).and_frequently hbad)
  have hm {a b : R} (hab : a.val ≤ b.val) : f a ≤ f b := by
    refine inf_le_inf_left _ (principal_mono.mpr fun n hn => ⟨hn.1,fun h => hn.2 ?_⟩)
    exact h.weaken le_rfl (mul_le_mul_of_nonneg_right hab hn.1)
  have : Nonempty R := ⟨⟨1,one_pos⟩⟩
  have hd : Directed (· ≥ ·) f := fun a b =>
    ⟨⟨min a.val b.val,lt_min a.prop b.prop⟩,hm (min_le_left ..),hm (min_le_right ..)⟩
  have := iInf_neBot_of_directed' hd hne
  refine ⟨iInf f,inferInstance,(iInf_le f ⟨1,one_pos⟩).trans inf_le_left,fun δ hδ => ?_⟩
  have hs : S ⟨δ,hδ⟩ ∈ iInf f := le_principal_iff.mp ((iInf_le f ⟨δ,hδ⟩).trans inf_le_right)
  exact (eventually_mem_set.mpr hs).mono fun n hn => hn.2

/-- The choice of one polynomial at stage n works simultaneously for
all upper bounds on its coefficients. -/
theorem small_equation {l : Filter ι} {X : ι → I → ℚ} {D : ℕ} (hh : Tendsto H l atTop)
    (hD : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, ¬NoRelation D (δ * H n) (X n)) :
    ∃ p : ι → MvPolynomial I ℤ,
      (∀ᶠ n in l, p n ≠ 0 ∧ (p n).totalDegree ≤ D ∧ eval₂ (Int.castRingHom ℚ) (X n) (p n) = 0) ∧
      ∀ d, Tendsto (fun n => height ((p n).coeff d : ℚ) / H n) l (𝓝 0) := by
  choose p hp using fun n => minimizing D (X n)
  refine ⟨p,?_,fun d => ?_⟩
  · filter_upwards [hD 1 one_pos] with n hn
    obtain ⟨a,b,c,_⟩ := hp n _ hn
    exact ⟨a,b,c⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun δ hδ => ?_⟩
  · filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
    exact ha.trans_le (div_nonneg (height_nonneg _) hn.le)
  · filter_upwards [hh.eventually (eventually_gt_atTop 0),hD δ hδ] with n hn he
    rw [div_lt_iff₀ hn,height_intCast,Real.log_lt_iff_lt_exp (by positivity)]
    exact max_lt (by simpa using Real.exp_lt_exp.mpr (mul_pos hδ hn)) ((hp n _ he).2.2.2 d)

variable [Fintype I]

/-- If fixed-degree integral equations with coefficients of height o(H)
hold, the equation over the small field forces all coefficients to vanish
simultaneously on a large set. -/
theorem vanish {X : ι → I → ℚ} (hh : Tendsto H u atTop)
    (hy : AlgebraicIndependent (k hh) (values u X)) {D : ℕ} (p : ι → MvPolynomial I ℤ)
    (hd : ∀ᶠ n in u, (p n).totalDegree ≤ D)
    (hv : ∀ᶠ n in u, eval₂ (Int.castRingHom ℚ) (X n) (p n) = 0)
    (hc : ∀ d, Tiny u H (fun n => ((p n).coeff d : ℚ))) :
    ∀ᶠ n in u, p n = 0 := by
  classical
  let s := shape I D
  let c (n : ι) d : ℚ := (p n).coeff d
  let b d : k hh := ⟨Ultrafield.mk (fun n => c n d), mk_mem_small.mpr (hc d)⟩
  have he : ∀ᶠ n in u, eval (X n) (pack s (c n)) = 0 := by
    filter_upwards [hd,hv] with n hdn hvn
    rw [eval₂_eq_eval_map] at hvn
    conv at hvn =>
      lhs
      arg 2
      rw [← pack_eq (support_subset_shape hdn),pack_map]
    exact hvn
  have hz := Ultrafield.mk_eq_zero.mpr he
  rw [pack_eval] at hz
  have hp : pack s b = 0 := by
    apply (algebraicIndependent_iff.mp hy)
    change eval₂ (algebraMap (k hh) (Q u)) (values u X) (pack s b) = 0
    rw [eval₂_eq_eval_map,pack_map]
    exact hz
  have hall : ∀ᶠ n in u, ∀ d ∈ s, (p n).coeff d = 0 := by
    refine (s.eventually_all).mpr ?_
    intro d hds
    have hb : b d = 0 := by
      simpa [pack_coeff,hds] using congrArg (fun r : MvPolynomial I (k hh) => r.coeff d) hp
    have hzero : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => c n d) = 0 :=
      (map_eq_zero (k hh).subtype).mpr hb
    exact (Ultrafield.mk_eq_zero.mp hzero).mono fun n hn => Int.cast_eq_zero.mp hn
  filter_upwards [hall,hd] with n hn hnd
  by_contra hne
  obtain ⟨d,hdd⟩ := MvPolynomial.support_nonempty.mpr hne
  exact mem_support_iff.mp hdd (hn d (support_subset_shape hnd hdd))

/-- Independence over k is equivalent to a positive (degree-dependent)
lower bound on the normalized log-size of an integer relation. -/
theorem independent_iff {X : ι → I → ℚ} (hh : Tendsto H u atTop) :
    AlgebraicIndependent (k hh) (values u X) ↔ DegreeTest u H X := by
  classical
  refine ⟨fun hy D _ => ?_, independent_of_test hh⟩
  by_contra hn
  push Not at hn
  obtain ⟨p,hp,hc⟩ := small_equation (D := D) (X := X) hh fun δ hδ => hn δ hδ
  have hv := vanish hh hy p (hp.mono fun _ h => h.2.1) (hp.mono fun _ h => h.2.2) hc
  obtain ⟨n,h,h0⟩ := (hp.and hv).exists
  exact h.1 h0

end Independence

end VojtaGVF.Relations
