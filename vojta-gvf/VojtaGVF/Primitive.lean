module

public import VojtaGVF.JointHeight
public import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# 命題 2.5 の斉次方程式と原始化

各場所で点と各方程式を別々に原始化し、剰余体で方程式を計算する。
点で零になる式は局所 Weil 関数の最小値からだけ取り除く。
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory IsLocalRing
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry ArithmeticJacobian
open scoped Classical

namespace VojtaGVF.Projective
open Joint
variable {K A J : Type} [Field K] [NumberField K] [Fintype A]
  {B : J → Type} [∀ j, Fintype (B j)] (w : FinPlace K)

/-- A normalizing scalar exists even for a zero list; the latter stays zero. -/
structure Normalizer {D : Type} (x : D → K) where
  c : K
  ne : c ≠ 0
  size : x ≠ 0 → w.abv c = normMax w.abv x

def normalize {D : Type} [Finite D] (x : D → K) : Normalizer w x := by
  apply Classical.choice
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun h => (h hx).elim⟩
  obtain ⟨i, _⟩ := Function.ne_iff.mp hx
  let : Nonempty D := ⟨i⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun i => w.abv (x i))
  exact ⟨x j, fun he => (pos w.abv hx).ne (by rwa [he, map_zero] at hj), fun _ => hj⟩

namespace Normalizer
variable {w} {D : Type} [Finite D] {x : D → K} (c : Normalizer w x)

def lift (i : D) : finRing w :=
  ⟨x i / c.c, (mem_finRing w _).mpr (by
    rw [map_div₀, div_le_one (w.abv.pos c.ne)]
    by_cases hx : x = 0
    · rw [congrFun hx i, Pi.zero_apply, map_zero]; exact w.abv.nonneg _
    rw [c.size hx]
    exact le_ciSup (Set.finite_range (fun j => w.abv (x j))).bddAbove i)⟩

def red (i : D) : ResidueField (finRing w) := residue _ (c.lift i)

theorem primitive (hx : x ≠ 0) : c.red ≠ 0 := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  let : Nonempty D := ⟨i⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun i => w.abv (x i))
  refine Function.ne_iff.mpr ⟨j, ?_⟩
  change residue _ (c.lift j) ≠ 0
  rw [residue_ne_zero_iff_isUnit, val_unit]
  change 1 ≤ w.abv (x j / c.c)
  rw [map_div₀, le_div_iff₀ (w.abv.pos c.ne), one_mul,c.size hx]
  exact hj.ge

end Normalizer

variable {w} {q : ∀ j, B j → A → ℕ} {d : J → ℕ}
  {x : A → K} {a : ∀ j, B j → K}

/-- Unfold the evaluation in the ordinary residue field. This works with
any normalizers, including terms whose homogeneous values are zero. -/
theorem reduction_iff (c : Normalizer w x) (j : J) (e : Normalizer w (a j))
    (hq : ∀ b, ∑ i, q j b i = d j) :
    (∑ b, e.red b * ∏ i, c.red i ^ q j b i) = 0 ↔
      w.abv (evaluate q x a j) < w.abv e.c * w.abv c.c ^ d j := by
  let r := ∑ b, e.lift b * ∏ i, c.lift i ^ q j b i
  have hm : residue _ r = ∑ b, e.red b * ∏ i, c.red i ^ q j b i := by
    simp only [r, map_sum, map_mul, map_prod, map_pow, Normalizer.red]
  have he : (finRing w).subtype r = evaluate q x a j / (e.c * c.c ^ d j) := by
    simp only [r, map_sum, map_mul, map_prod, map_pow, evaluate, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    change a j b / e.c * ∏ i, (x i / c.c) ^ q j b i =
      (a j b * ∏ i, x i ^ q j b i) / (e.c * c.c ^ d j)
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hq, div_mul_div_comm]
  rw [← hm, ← not_ne_iff, residue_ne_zero_iff_isUnit, val_unit, not_le]
  rw [ValuationSubring.subtype_apply] at he
  rw [he, map_div₀, map_mul, map_pow,
    div_lt_one (mul_pos (w.abv.pos e.ne) (pow_pos (w.abv.pos c.ne) _))]

/-- The actual point and every equation are reduced modulo the maximal ideal. -/
def meet (w : FinPlace K) (q : ∀ j, B j → A → ℕ) (x : A → K) (a : ∀ j, B j → K) : Prop :=
  ∀ j, evaluate q (normalize w x).red (fun k => (normalize w (a k)).red) j = 0

/-- Zero equations impose no condition. In particular, the choice of
primitive coordinates does not affect the answer. -/
theorem meet_iff (w : FinPlace K) (hq : ∀ j b, ∑ i, q j b i = d j) (hx : x ≠ 0) :
    meet w q x a ↔ ∀ j, evaluate q x a j ≠ 0 →
      w.abv (evaluate q x a j) < normMax w.abv (a j) * normMax w.abv x ^ d j := by
  refine forall_congr' fun j => ?_
  refine (reduction_iff (q := q) (d := d) (a := a) (normalize w x) j (normalize w (a j))
    (hq j)).trans ?_
  by_cases hv : evaluate q x a j = 0
  · rw [hv,map_zero]
    exact iff_of_true (mul_pos (w.abv.pos (normalize w _).ne)
      (pow_pos (w.abv.pos (normalize w _).ne) _)) (fun h => (h rfl).elim)
  have ha : a j ≠ 0 := fun h => hv (by simp [evaluate,h])
  rw [(normalize w x).size hx,(normalize w (a j)).size ha]
  exact ⟨fun h _ => h,fun h => h hv⟩

def primitiveCount (v : Place K) (q : ∀ j, B j → A → ℕ) (x : A → K) (a : ∀ j, B j → K) :=
  match v with
  | .inf _ => (0:ℝ)
  | .fin u => if meet u q x a then step (.fin u) else 0

/-- Retain only the nonzero values on the logarithmic side. -/
lemma primitive_eq (v : Place K) (hq : ∀ j b, ∑ i, q j b i = d j)
    (hx : x ≠ 0) {p : J → Prop} [Fintype (Subtype p)] [Nonempty (Subtype p)]
    (hp : ∀ j, p j ↔ evaluate q x a j ≠ 0) :
    primitiveCount v q x a =
      localCount (B := fun j : Subtype p => B j)
        v (fun j => d j) (fun j => q j) x (fun j => a j) := by
  cases v with
  | inf v => rw [primitiveCount,localCount]; split <;> rfl
  | fin v =>
    rw [primitiveCount,localCount]
    refine if_congr ?_ rfl rfl
    rw [meet_iff v hq hx, reduces]
    exact ⟨fun h j => h j ((hp j).mp j.prop),fun h j hj => h ⟨j,(hp j).mpr hj⟩⟩

section Forms
variable {ι E : Type} [Field E] (P : J → MvPolynomial A E)

abbrev terms (j : J) := ↥(P j).support

def exps (j : J) (b : terms P j) (i : A) := b.val i

def coeffs (j : J) (b : terms P j) := (P j).coeff b.val

lemma homogeneous {d : J → ℕ} (hd : ∀ j, (P j).IsHomogeneous (d j)) (j : J) (b : terms P j) :
    ∑ i, exps P j b i = d j := by
  rw [show (∑ i, exps P j b i) = Finsupp.degree b.val from (Finsupp.degree_eq_sum _).symm,
    Finsupp.degree_eq_weight_one]
  exact hd j (MvPolynomial.mem_support_iff.mp b.prop)

lemma value (x : A → E) (j : J) :
    evaluate (exps P) x (coeffs P) j = MvPolynomial.eval x (P j) := by
  rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort]
  rfl

variable {F : ι → Type} [∀ i, Field (F i)] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Ultrafield u F}

lemma specializes {x : A → E} {X : A → ∀ i, F i}
    {C : ∀ j, terms P j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (coeffs P j t)) (j : J) :
    Ultrafield.mk (u := u) (F := F) (fun i =>
      evaluate (exps P) (fun t => X t i) (fun k t => C k t i) j) =
      φ (MvPolynomial.eval x (P j)) := by
  have h : (fun i => evaluate (exps P) (fun t => X t i) (fun k t => C k t i) j) =
      ∑ b, C j b * ∏ t, X t ^ exps P j b t := by
    ext i
    simp only [evaluate, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
  rw [h, ← value, evaluate]
  simp only [map_sum, map_mul, map_prod, map_pow, hX, hC]

variable [Fintype J] [∀ i, NumberField (F i)] (L : ArithmeticLimit u H F φ)

/-- The local Weil function using only nonvanishing equations. -/
def weil (d : J → ℕ) (x : A → E) (hn : ∃ j, MvPolynomial.eval x (P j) ≠ 0)
    (v : AbsoluteValue E ℝ) : ℝ :=
  let p (j : J) := MvPolynomial.eval x (P j) ≠ 0
  letI : Nonempty (Subtype p) := Set.nonempty_coe_sort.mpr hn
  lambda (B := fun j : Subtype p => terms P j) v (fun j => d j) x
    (fun j => coeffs P j) (fun j => MvPolynomial.eval x (P j))

set_option maxHeartbeats 650000 in
theorem homogeneous_test (d : J → ℕ) (hd : ∀ j, (P j).IsHomogeneous (d j))
    {x : A → E} (hx : x ≠ 0) (hn : ∃ j, MvPolynomial.eval x (P j) ≠ 0)
    {X : A → ∀ i, F i} {C : ∀ j, terms P j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (coeffs P j t)) :
    let l v := weil P d x hn (L.G.abs v)
    (∀ v, 0 ≤ l v) ∧ Test L
      (fun z => primitiveCount z.2 (exps P) (fun t => X t z.1) (fun j t => C j t z.1))
      (fun v => cutoff (l v) (gap L v)) := by
  let p (j : J) := MvPolynomial.eval x (P j) ≠ 0
  let : Nonempty (Subtype p) := Set.nonempty_coe_sort.mpr hn
  let q' := fun j : Subtype p => exps P j
  let a' := fun j : Subtype p => coeffs P j
  have hq (j : Subtype p) : evaluate q' x a' j = MvPolynomial.eval x (P j) := value P x j
  have ha (j : Subtype p) : a' j ≠ 0 := by
    intro hz
    apply j.prop
    rw [← hq]
    simp [evaluate,hz]
  have h := cutoff_test (J := Subtype p) (B := fun j => terms P j) L
    (fun j => d j) q' (fun j => homogeneous P hd j) hx ha
    (fun j => (hq j).trans_ne j.prop) hX (C := fun j => C j) (fun j => hC j)
  rw [funext hq] at h
  refine ⟨h.1,h.2.replace ?_ ?ticks⟩
  case ticks =>
    rintro ⟨n,w⟩ -
    cases w with
    | inf _ => exact ⟨0,by simp [primitiveCount]⟩
    | fin w =>
      rw [primitiveCount]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
  have hnz : ∀ᶠ i in u, ∀ j, p j ↔ evaluate (exps P) (fun t => X t i)
      (fun k t => C k t i) j ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    have hz := specializes P hX hC j
    by_cases hj : p j
    · exact (Ultrafield.mk_ne_zero.mp (hz.trans_ne ((map_ne_zero φ).mpr hj))).mono
        fun i h => iff_of_true hj h
    · have he := of_not_not hj
      rw [he,map_zero] at hz
      exact (Ultrafield.mk_eq_zero.mp hz).mono fun i h => iff_of_false hj (not_not.mpr h)
  filter_upwards [nonzero_specializes hx hX,hnz] with i hi hz w
  exact (primitive_eq w (homogeneous P hd) hi hz).symm

/-- Proposition 2.5 for a finite system of actual homogeneous polynomials.
At a finite place we test all the equations in the residue field. No
hypothesis that every polynomial is nonzero at the given point. -/
theorem homogeneous_cutoff (d : J → ℕ) (hd : ∀ j, (P j).IsHomogeneous (d j))
    {x : A → E} (hx : x ≠ 0) (hn : ∃ j, MvPolynomial.eval x (P j) ≠ 0)
    {X : A → ∀ i, F i} {C : ∀ j, terms P j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (coeffs P j t)) :
    let l v := weil P d x hn (L.G.abs v)
    (∀ v, 0 ≤ l v) ∧ Integrable (fun v => cutoff (l v) (gap L v)) L.G.μ ∧
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      primitiveCount w (exps P) (fun t => X t i) (fun j t => C j t i)) / H i) u
      (𝓝 (∫ v, cutoff (l v) (gap L v) ∂L.G.μ)) := by
  obtain ⟨h,ht⟩ := homogeneous_test P L d hd hx hn hX hC
  exact ⟨h,ht.integral⟩

end Forms

end VojtaGVF.Projective
