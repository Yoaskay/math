module

public import VojtaGVF.DepthHeight
public import VojtaGVF.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
§12.1. Integer coordinates and the independent scalars.
All selections are from finite sets. No saturation is used.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory IntermediateField
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF
open Sequences

variable {ι I L : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {η : ℝ} [Fintype L] [Fintype I]

/-- Extract a whole family over a prescribed, finitely generated
extension using the surplus of transcendence degree. -/
lemma Avoid.family {F E : Type} [Field F] [Field E] [Algebra F E]
    (y : L → E) (I : Type) [Fintype I] {x : Fin (Fintype.card I + Fintype.card L) → E}
    (hx : AlgebraicIndependent F x) :
    ∃ z : I → E, AlgebraicIndependent (adjoin F (Set.range y)) z ∧ ∀ i, z i ∈ Set.range x := by
  let K : IntermediateField F E := ⊥
  let M := adjoin F (Set.range y)
  let N := M.adjoinSet (Set.range x)
  have hr : Cardinal.mk (Fin (Fintype.card I + Fintype.card L)) ≤ K.relDegree (M ⊔ N) := by
    apply mk_le_relDegree (ai_bot.mpr hx)
    intro i
    apply le_acl
    rw [bot_sup_eq]
    apply (show N ≤ M ⊔ N from le_sup_right)
    rw [show N = M.adjoinSet (Set.range x) from rfl,adjoinSet_eq]
    exact (show adjoin F _ ≤ M ⊔ adjoin F (Set.range x) from le_sup_right)
      (subset_adjoin _ _ (Set.mem_range_self i))
  have hm : K.relDegree M ≤ Fintype.card L := by
    simpa only [K,adjoinSet_bot,Cardinal.mk_fintype] using relDegree_adjoinSet_le K y
  have hl := hr.trans ((relDegree_triangle K M N).trans (add_le_add_left hm _))
  rw [Cardinal.mk_fin,Nat.cast_add,add_comm (Fintype.card L : Cardinal)] at hl
  have he : Cardinal.mk I ≤ M.relDegree N := by
    rw [Cardinal.mk_fintype]
    exact (Cardinal.add_nat_le_add_nat_iff _).mp hl
  rw [show N = M.adjoinSet (Set.range x) from rfl,relDegree_adjoinSet,trdeg_adjoin_eq_cRk] at he
  exact exists_ai_of_le_cRk he

/-- Simultaneous integer choices of size exp(ηH) independent
over any prescribed finite list of parameters of arbitrary height. -/
theorem Avoid.scalars (y : L → Q u) (I : Type) [Fintype I]
    (hh : Tendsto H u atTop) (hη : 0 < η) :
    ∃ t : ι → I → ℕ, (∀ n i, 0 < t n i) ∧ (∀ᶠ n in u, ∀ i, t n i ≤ Real.exp (η * H n)) ∧
      AlgebraicIndependent (adjoin (k hh) (Set.range y))
        (values u (fun n i => (t n i : ℚ))) := by
  let b (n) := Real.exp (η/2 * H n)
  let f (j : ℕ) : ℚ := (j+1 : ℕ)
  let S (n) := (Finset.range ⌈b n⌉₊).image f
  have hS (n) : b n ≤ (S n).card := by
    have hf : Function.Injective f := fun _ _ h => Nat.succ.inj (Nat.cast_injective h)
    rw [show S n = _ from rfl,Finset.card_image_of_injective _ hf,Finset.card_range]
    exact Nat.le_ceil _
  obtain ⟨X,hX,hind⟩ := Avoid.independent (Fintype.card I + Fintype.card L) hh (half_pos hη) hS
  obtain ⟨z,hz,hz'⟩ := Avoid.family y I hind
  choose j hj using hz'
  choose r hr he using fun n i => Finset.mem_image.mp (hX n (j i))
  refine ⟨fun n i => r n i + 1, fun _ _ => Nat.succ_pos _,?_,?_⟩
  · have hb : Tendsto b u atTop := Real.tendsto_exp_atTop.comp (hh.const_mul_atTop (half_pos hη))
    filter_upwards [hb.eventually (eventually_ge_atTop 2)] with n hn i
    calc
      _ ≤ (⌈b n⌉₊ : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp (hr n i))
      _ ≤ b n * b n := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by nlinarith)
      _ = _ := by unfold b; rw [← Real.exp_add,← add_mul,add_halves]
  have e : values u (fun n i => ((r n i + 1 : ℕ) : ℚ)) = z := by
    funext i
    rw [← hj i]
    exact congrArg Ultrafield.mk (funext fun n => he n i)
  rwa [e]

namespace Marked.Pairs

/-- Passing from independent ratios to independent entries. The first
r entries and the second r entries are indexed by the two halves of a sum. -/
lemma independent {F K : Type} [Field F] [Field K] [Algebra F K] {a b t y : I → K}
    (hy : AlgebraicIndependent F y) (ha : ∀ i, a i ≠ 0)
    (ht : AlgebraicIndependent (adjoin F (Set.range (Sum.elim a b))) t)
    (hr : ∀ i, y i ∈ adjoin F (Set.range fun i => b i / a i)) :
    AlgebraicIndependent F (Sum.elim (fun i => t i * a i) (fun i => t i * b i)) := by
  let M := adjoin F (Set.range (Sum.elim a b))
  let N := adjoin F (Set.range fun i => b i / a i)
  have sub : N ≤ M := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact M.div_mem (subset_adjoin _ _ (Set.mem_range_self (Sum.inr i)))
      (subset_adjoin _ _ (Set.mem_range_self (Sum.inl i)))
  have he : AlgebraicIndependent M (fun i => t i * a i) := by
    refine ht.replace_singletons ?_
    intro i
    let L := adjoin M {t i * a i}
    have h : a i ∈ M := subset_adjoin _ _ (Set.mem_range_self (Sum.inl i))
    have hm : a i ∈ L := L.algebraMap_mem ⟨_,h⟩
    apply mem_acl.mp
    apply le_acl
    have hv := L.div_mem (subset_adjoin M {t i * a i} (Set.mem_singleton _)) hm
    rw [mul_div_cancel_right₀ _ (ha i)] at hv
    exact hv
  have hall := ai_sum_iff.mpr ⟨hy,he.mono_base ((adjoin_le_iff.mpr (Set.range_subset_iff.mpr hr)).trans sub)⟩
  let L := adjoin F (Set.range (Sum.elim (fun i => t i * a i) (fun i => t i * b i)))
  have h1 (i) : t i * a i ∈ L := subset_adjoin _ _ (Set.mem_range_self (Sum.inl i))
  have h2 (i) : t i * b i ∈ L := subset_adjoin _ _ (Set.mem_range_self (Sum.inr i))
  have hn : N ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change b i / a i ∈ L
    rw [← mul_div_mul_left (b i) (a i) (ht.ne_zero i)]
    exact L.div_mem (h2 i) (h1 i)
  apply hall.replace_finite
  rintro (i|i) <;> apply mem_acl.mp <;> apply le_acl
  · exact hn (hr i)
  · exact h1 i

/-- Complete a primitive row with bounded coefficients. -/
lemma bezout {a b : ℤ} (h : IsCoprime a b) :
    ∃ c d : ℤ, a*d-b*c = 1 ∧ |c| ≤ |a|+1 ∧ |d| ≤ |b|+1 := by
  by_cases h0 : b = 0
  · subst b
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp h) with rfl|rfl
    · exact ⟨0,1,by norm_num⟩
    · exact ⟨0,-1,by norm_num⟩
  obtain ⟨e,f,he⟩ := h
  let d := e % b
  let c := -(f+a*(e/b))
  have hd : |d| ≤ |b| := by
    rw [abs_of_nonneg (Int.emod_nonneg _ h0)]
    exact (Int.emod_lt_abs _ h0).le
  have he' : a*d-b*c = 1 := by
    unfold c d
    rw [Int.emod_def]
    linear_combination he
  refine ⟨c,d,he',?_,hd.trans (by omega)⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h0)
  calc
    |b| * |c| = |a*d-1| := by rw [← abs_mul,show b*c=a*d-1 by linarith only [he']]
    _ ≤ |a| * |d| + 1 := by simpa [abs_mul] using abs_sub (a*d) 1
    _ ≤ |a| * |b| + |b| := add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (Int.one_le_abs h0)
    _ = _ := by ring

structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det : a*d-b*c = 1

namespace Frame
variable (U : Frame)

def left (x : ℚ) := U.a * x.num + U.b * x.den
def right (x : ℚ) := U.c * x.num + U.d * x.den

/-- The old integral form expressed in the new coordinates. -/
def pull (p : ℚ × ℚ) : ℤ × ℤ :=
  ((primitive p).1 * U.d - (primitive p).2 * U.c,
    (primitive p).2 * U.a - (primitive p).1 * U.b)

lemma evaluate (p : ℚ × ℚ) (x : ℚ) (t : ℕ) :
    (U.pull p).1 * (t * U.left x) + (U.pull p).2 * (t * U.right x) = t * integerValue p x := by
  simp only [pull,left,right,integerValue]
  linear_combination t * ((primitive p).1*x.num + (primitive p).2*x.den) * U.det

lemma num (x : ℚ) : U.d * U.left x - U.b * U.right x = x.num := by
  unfold left right
  linear_combination x.num * U.det

lemma den (x : ℚ) : U.a * U.right x - U.c * U.left x = x.den := by
  unfold left right
  linear_combination (x.den : ℤ) * U.det

lemma recover (x : ℚ) (h : U.left x ≠ 0) :
    ((U.d : ℚ) - U.b * (U.right x / (U.left x : ℚ))) /
      (U.a * (U.right x / (U.left x : ℚ)) - U.c) = x := by
  have h' := Int.cast_ne_zero (α := ℚ) |>.mpr h
  have hn : (U.d : ℚ) * U.left x - U.b * U.right x = x.num := by exact_mod_cast U.num x
  have hd : (U.a : ℚ) * U.right x - U.c * U.left x = x.den := by exact_mod_cast U.den x
  rw [← mul_div_mul_right _ _ h',sub_mul,sub_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ h',
    hn,hd,x.num_div_den]

def Bounded (r : ℝ) := ‖U.a‖ ≤ r ∧ ‖U.b‖ ≤ r ∧ ‖U.c‖ ≤ r ∧ ‖U.d‖ ≤ r

lemma right_le (x : ℚ) {r : ℝ} (h : U.Bounded r) :
    ‖U.right x‖ ≤ 2 * r * Real.exp (height x) := by
  have h0 := (norm_nonneg _).trans h.1
  rw [Relations.exp_height]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Int.norm_natCast,two_mul,add_mul]
  exact add_le_add (mul_le_mul h.2.2.1 (le_max_left ..) (norm_nonneg _) h0)
    (mul_le_mul h.2.2.2 (le_max_right ..) (Nat.cast_nonneg _) h0)

end Frame

variable {J : I → Type} [∀ i, Fintype (J i)]

omit [Fintype I] in
lemma markSize_nonneg (m : Marks ℚ J) (i : I) : 0 ≤ markSize m i :=
  (height_nonneg _).trans (le_largest (fun j => height ((m i j).1 / (m i j).2)) none)

omit [Fintype I] in
lemma primitive_le (m : Marks ℚ J) (i : I) (j : Option (J i)) :
    ‖(primitive (m i j)).1‖ ≤ Real.exp (markSize m i) ∧
    ‖(primitive (m i j)).2‖ ≤ Real.exp (markSize m i) := by
  have h := (primitive_height (m i j)).le.trans (Real.exp_le_exp.mpr
    (le_largest (fun j => height ((m i j).1 / (m i j).2)) j))
  rw [infinity_int,infinity_int] at h
  exact max_le_iff.mp h

omit [Fintype I] in
/-- Select the smallest value and perform a bounded integral change of coordinates. -/
theorem minimize (m : Marks ℚ J) (x : I → ℚ) (i : I) :
    ∃ U : Frame, U.Bounded (2 * Real.exp (markSize m i)) ∧
      Real.log ‖U.left (x i)‖ = least m x i ∧ (Regular m x → U.left (x i) ≠ 0) := by
  obtain ⟨j,hj⟩ := (least_spec m x i).1
  have hp : IsCoprime (primitive (m i j)).1 (primitive (m i j)).2 := by
    by_cases h : m i j = 0
    · simp [h,primitive,isCoprime_one_left]
    exact (primitive_spec h).1
  obtain ⟨c,d,he,hc,hd⟩ := bezout hp
  refine ⟨⟨_,_,_,_,he⟩,?_,hj.symm,fun hr => integerValue_ne (hr i j)⟩
  have h : 1 ≤ Real.exp (markSize m i) := Real.one_le_exp (markSize_nonneg m i)
  obtain ⟨h1,h2⟩ := primitive_le m i j
  have hc' : ‖c‖ ≤ ‖(primitive (m i j)).1‖+1 := by
    simp only [Int.norm_eq_abs,← Int.cast_abs]
    exact_mod_cast hc
  have hd' : ‖d‖ ≤ ‖(primitive (m i j)).2‖+1 := by
    simp only [Int.norm_eq_abs,← Int.cast_abs]
    exact_mod_cast hd
  simp only [Frame.Bounded]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,h1,h2,hc',hd']

variable {P : ι → Marks ℚ J} {X : ι → I → ℚ} {U : ι → I → Frame}

omit [Fintype I] in
lemma int_small (hh : Tendsto H u atTop)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (i : I) (z : ι → ℤ) (hz : ∀ n, ‖z n‖ ≤ 2 * Real.exp (markSize (P n) i)) :
    Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => (z n : ℚ)) ∈ k hh := by
  apply mk_mem_small.mpr
  have h := (hh.const_div_atTop (Real.log 2)).add (markSize_negligible hh ht i)
  rw [zero_add] at h
  apply tiny_bound hh h
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  rw [← add_div,height_intCast]
  apply div_le_div_of_nonneg_right _ hn.le
  have eq := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos (markSize (P n) i)).ne'
  rw [Real.log_exp] at eq
  rw [← eq]
  exact Real.log_le_log (by positivity)
    (max_le (by linarith [Real.one_le_exp (markSize_nonneg (P n) i)]) (hz n))

omit [Fintype I] in
lemma frame_small (hh : Tendsto H u atTop)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hU : ∀ n i, (U n i).Bounded (2 * Real.exp (markSize (P n) i)))
    (f : Frame → ℤ) (hf : ∀ (F : Frame) (r), F.Bounded r → ‖f F‖ ≤ r) (i : I) :
    Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => (f (U n i) : ℚ)) ∈ k hh :=
  int_small hh ht i _ (fun n => hf _ _ (hU n i))

def entries (X : ι → I → ℚ) (U : ι → I → Frame) (n : ι) : I ⊕ I → ℤ :=
  Sum.elim (fun i => (U n i).left (X n i)) (fun i => (U n i).right (X n i))

def scaled (X : ι → I → ℚ) (U : ι → I → Frame) (t : ι → I → ℕ) (n : ι) (j : I ⊕ I) : ℤ :=
  t n (Sum.elim id id j) * entries X U n j

def germs {B : Type} (u : Ultrafilter ι) (z : ι → B → ℤ) : B → Q u :=
  values u (fun n j => (z n j : ℚ))

lemma scaled_independent (hh : Tendsto H u atTop)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hU : ∀ n i, (U n i).Bounded (2 * Real.exp (markSize (P n) i)))
    (hl : ∀ᶠ n in u, ∀ i, (U n i).left (X n i) ≠ 0)
    (hy : AlgebraicIndependent (k hh) (values u X))
    {t : ι → I → ℕ}
    (h : AlgebraicIndependent (adjoin (k hh) (Set.range (germs u (entries X U))))
      (values u fun n i => (t n i : ℚ))) :
    AlgebraicIndependent (k hh) (germs u (scaled X U t)) := by
  let a i := germs u (entries X U) (.inl i)
  let b i := germs u (entries X U) (.inr i)
  let z := values u (fun n i => (t n i : ℚ))
  have h0 : germs u (entries X U) = Sum.elim a b := funext fun j => by cases j <;> rfl
  have h1 : germs u (scaled X U t) = Sum.elim (fun i => z i * a i) (fun i => z i * b i) := by
    funext j
    cases j <;> simp only [germs,values,scaled,Int.cast_mul,Int.cast_natCast,Sum.elim_inl,
      Sum.elim_inr,id_eq,a,b,z,← map_mul] <;> rfl
  have hn (i) : a i ≠ 0 :=
    Ultrafield.mk_ne_zero.mpr (hl.mono fun n hn => Int.cast_ne_zero.mpr (hn i))
  rw [h0] at h
  rw [h1]
  refine independent hy hn h ?_
  intro i
  let M := adjoin (k hh) (Set.range fun i => b i / a i)
  let w (f : Frame → ℤ) : Q u := Ultrafield.mk (fun n => (f (U n i) : ℚ))
  have hw (f : Frame → ℤ) (hf : ∀ (B : Frame) (r), B.Bounded r → ‖f B‖ ≤ r) :
      w f ∈ M := M.algebraMap_mem ⟨_,frame_small hh ht hU f hf i⟩
  have hr : b i / a i ∈ M := subset_adjoin _ _ (Set.mem_range_self _)
  have he : values u X i = (w Frame.d - w Frame.b * (b i / a i)) /
      (w Frame.a * (b i / a i) - w Frame.c) := by
    simp only [w,b,a,values,germs,div_eq_mul_inv,← Ultrafield.mk_inv,← map_mul,← map_sub]
    apply Ultrafield.mk_eq_mk.mpr
    filter_upwards [hl] with n hn
    simpa only [Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,entries,Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv] using
      ((U n i).recover (X n i) (hn i)).symm
  rw [he]
  exact M.div_mem (M.sub_mem (hw _ (fun _ _ v => v.2.2.2))
    (M.mul_mem (hw _ (fun _ _ v => v.2.1)) hr))
    (M.sub_mem (M.mul_mem (hw _ (fun _ _ v => v.1)) hr) (hw _ (fun _ _ v => v.2.2.1)))

/-- Increasing the size of the second entry costs at most
log 4 plus the largest coefficient height, before the common scaling. -/
lemma cost {x : ℚ} {V : Frame} {r : ℝ} (h : V.Bounded (2 * Real.exp r))
    (hle : V.left x ≠ 0) (hre : V.right x ≠ 0) {t : ℕ} (ht : 0 < t)
    {B : ℝ} (hb : (t : ℝ) ≤ Real.exp B) :
    Real.log ‖t * V.left x‖ + Real.log ‖t * V.right x‖ ≤
      height x + Real.log ‖V.left x‖ + 2 * B + (Real.log 4 + r) := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hl := (Real.log_le_iff_le_exp ht').mpr hb
  have hr : Real.log ‖V.right x‖ ≤ Real.log 4 + r + height x := by
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hre)).mpr
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 4)]
    exact (V.right_le x h).trans_eq (by ring)
  rw [norm_mul,norm_mul,Int.norm_natCast,Real.log_mul ht'.ne' (norm_ne_zero_iff.mpr hle),
    Real.log_mul ht'.ne' (norm_ne_zero_iff.mpr hre)]
  linarith only [hl,hr]

def logSum {B : Type} [Fintype B] (z : B → ℤ) := ∑ j, Real.log ‖z j‖

def baseCost (m : Marks ℚ J) (x : I → ℚ) := ∑ i, (height (x i) + least m x i)

def error (m : Marks ℚ J) := ∑ i, (Real.log 4 + markSize m i)

lemma error_small (hh : Tendsto H u atTop) (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) :
    Tendsto (fun n => error (P n) / H n) u (𝓝 0) := by
  have h (i) := (hh.const_div_atTop (Real.log 4)).add (markSize_negligible hh ht i)
  simpa only [error,Finset.sum_div,add_div,add_zero,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun i _ => h i

/-- Independent integral pairs, without any assumption on an excess.
The entries are nonzero on a common large set, and the error apart
from 2rηH is independent of the chosen scalars. -/
theorem rescale (hh : Tendsto H u atTop) (hη : 0 < η)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) :
    ∃ (U : ι → I → Frame) (t : ι → I → ℕ),
      (∀ n i, (U n i).Bounded (2 * Real.exp (markSize (P n) i))) ∧
      AlgebraicIndependent (k hh) (germs u (scaled X U t)) ∧
      ∀ᶠ n in u, (∀ j, scaled X U t n j ≠ 0) ∧
        (∀ i, 0 < t n i ∧ t n i ≤ Real.exp (η * H n)) ∧
        logSum (scaled X U t n) ≤ baseCost (P n) (X n) +
          2 * Fintype.card I * η * H n + error (P n) := by
  choose U hU hv h0 using fun n i => minimize (P n) (X n) i
  obtain ⟨t,ht',hc,hi⟩ := Avoid.scalars (germs u (entries X U)) I hh hη
  have hl : ∀ᶠ n in u, ∀ i, (U n i).left (X n i) ≠ 0 :=
    hr.mono fun n h i => h0 n i h
  have hind := scaled_independent hh ht hU hl hy hi
  have hn : ∀ᶠ n in u, ∀ j, scaled X U t n j ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    have he : ∀ᶠ n in u, (scaled X U t n j : ℚ) ≠ 0 := Ultrafield.mk_ne_zero.mp (hind.ne_zero j)
    exact he.mono fun _ h => Int.cast_ne_zero.mp h
  refine ⟨U,t,hU,hind,?_⟩
  filter_upwards [hl,hn,hc] with n h hn' hc'
  refine ⟨hn',fun i => ⟨ht' n i,hc' i⟩,?_⟩
  have hcost (i) :
      Real.log ‖scaled X U t n (.inl i)‖ + Real.log ‖scaled X U t n (.inr i)‖ ≤
      height (X n i) + least (P n) (X n) i + 2 * (η * H n) +
      (Real.log 4 + markSize (P n) i) := by
    have h' : (U n i).right (X n i) ≠ 0 :=
      right_ne_zero_of_mul (show (t n i : ℤ) * (U n i).right (X n i) ≠ 0 from hn' (.inr i))
    rw [← hv n i]
    exact cost (hU n i) (h i) h' (ht' n i) (hc' i)
  rw [logSum,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)).trans_eq ?_
  simp only [baseCost,error,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

omit [Fintype I] in
/-- The transformed integer forms still have small coefficients. -/
theorem pull_small (hh : Tendsto H u atTop)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hU : ∀ n i, (U n i).Bounded (2 * Real.exp (markSize (P n) i)))
    (i : I) (j : Option (J i)) (b : Bool) :
    Tiny u H (fun n => ((coeff ((U n i).pull (P n i j)) b : ℤ) : ℚ)) := by
  have ha := int_small hh ht i (fun n => (primitive (P n i j)).1) fun n =>
    (primitive_le _ i j).1.trans (by linarith [Real.exp_pos (markSize (P n) i)])
  have hb := int_small hh ht i (fun n => (primitive (P n i j)).2) fun n =>
    (primitive_le _ i j).2.trans (by linarith [Real.exp_pos (markSize (P n) i)])
  have h (f : Frame → ℤ) (hf : ∀ (F : Frame) (r), F.Bounded r → ‖f F‖ ≤ r) :=
    frame_small hh ht hU f hf i
  apply (mk_mem_small (hh := hh)).mp
  cases b <;> simp only [coeff,Frame.pull,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub,
    Int.cast_mul]
  · have hu := (k hh).sub_mem
      ((k hh).mul_mem hb (h Frame.a (fun _ _ r => r.1)))
      ((k hh).mul_mem ha (h Frame.b (fun _ _ r => r.2.1)))
    rw [← map_mul,← map_mul,← map_sub] at hu
    exact hu
  have hu := (k hh).sub_mem
    ((k hh).mul_mem ha (h Frame.d (fun _ _ r => r.2.2.2)))
    ((k hh).mul_mem hb (h Frame.c (fun _ _ r => r.2.2.1)))
  rw [← map_mul,← map_mul,← map_sub] at hu
  exact hu

end Marked.Pairs
end VojtaGVF
