module

public import VojtaGVF.Excess
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The marked-line inequality for finite *sets* in the projective line
over the small field. At a rational prime, compare actual points of the
projective line over the residue field, including the point at infinity. -/

@[expose] public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.Marked.PLine
open Sequences

abbrev Line (K : Type) [Field K] := Projectivization K (K × K)

theorem equal_iff {K : Type} [Field K] {v w : K × K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K v hv = Projectivization.mk K w hw ↔ delta v w = 0 := by
  rw [Projectivization.mk_eq_mk_iff', delta, sub_eq_zero]
  constructor
  · rintro ⟨a,rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  intro h
  by_cases h₁ : w.1 = 0
  · have h₂ : w.2 ≠ 0 := fun e => hw (Prod.ext h₁ e)
    refine ⟨v.2/w.2, Prod.ext ?_ (div_mul_cancel₀ _ h₂)⟩
    change _ / _ * w.1 = _
    rw [h₁, mul_zero]
    exact mul_right_cancel₀ h₂ (by rw [zero_mul, h, h₁, zero_mul])
  refine ⟨v.1/w.1, Prod.ext (div_mul_cancel₀ _ h₁) ?_⟩
  change _ / _ * w.2 = _
  rw [div_mul_eq_mul_div, div_eq_iff h₁, h, mul_comm]

variable (p : Nat.Primes)
local instance : Fact (Nat.Prime p.val) := ⟨p.prop⟩

def reducePair (a b : ℤ) (h : IsCoprime a b) : Line (ZMod p.val) :=
  Projectivization.mk _ ((a : ZMod p.val), (b : ZMod p.val)) (by
    intro e
    have ha : (a : ZMod p.val) = 0 := congrArg Prod.fst e
    have hb : (b : ZMod p.val) = 0 := congrArg Prod.snd e
    have h' := h.map (Int.castRingHom (ZMod p.val))
    simp [ha,hb] at h')

theorem reducePair_eq {a b c d : ℤ} (h : IsCoprime a b) (h' : IsCoprime c d) :
    reducePair p a b h = reducePair p c d h' ↔ (p.val : ℤ) ∣ a*d-c*b := by
  unfold reducePair
  rw [equal_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_mul]
  rfl

lemma primitive_coprime (v : ℚ × ℚ) : IsCoprime (primitive v).1 (primitive v).2 := by
  by_cases h : v = 0
  · simp [h,primitive,isCoprime_one_left]
  exact (primitive_spec h).1

/-- On the exceptional stages where both coordinates vanish, return infinity.
Those stages are eventually excluded for each of the finitely many marks. -/
def reduce (v : ℚ × ℚ) : Line (ZMod p.val) :=
  reducePair p _ _ (primitive_coprime v)

theorem affine (x : ℚ) : reduce p (x,1) = reducePair p _ _ x.isCoprime_num_den := by
  rw [reduce,reducePair_eq]
  simp [primitive]

def equation {K : Type} [Field K] (v : K × K) := (v.2, -v.1)

theorem hit_iff (x : ℚ) {v : ℚ × ℚ} (hv : v ≠ 0) :
    vp p (form (equation v) x) <
      Projective.normMax (vp p) (coeff (equation v)) * max 1 (vp p x) ↔
      reduce p (x,1) = reduce p v := by
  obtain ⟨h,t,ht,he⟩ := primitive_spec hv
  have hm : equation v = (t * (primitive v).2,t * ((-(primitive v).1 : ℤ) : ℚ)) := by
    have e₁ : v.1 = t * (primitive v).1 := congrArg Prod.fst he
    have e₂ : v.2 = t * (primitive v).2 := congrArg Prod.snd he
    simp [equation,e₁,e₂]
  have e := incidence p h.symm.neg_right x.isCoprime_num_den
    (Int.natCast_ne_zero.mpr x.den_nz) ht
  rw [hm, affine, reduce, reducePair_eq]
  simpa only [Int.cast_natCast, Rat.num_div_den, neg_mul, ← sub_eq_add_neg,
    mul_comm (primitive v).2 x.num] using e

theorem reduce_eq {v w : ℚ × ℚ} (hv : v ≠ 0) (hw : w ≠ 0) (h : delta v w = 0) :
    reduce p v = reduce p w := by
  obtain ⟨_,t,ht,et⟩ := primitive_spec hv
  obtain ⟨_,s,hs,es⟩ := primitive_spec hw
  rw [reduce,reduce,reducePair_eq]
  suffices (primitive v).1*(primitive w).2-(primitive w).1*(primitive v).2 = 0 by
    rw [this]; exact dvd_zero _
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  apply mul_left_cancel₀ (mul_ne_zero ht hs)
  rw [mul_zero]
  rw [et,es] at h
  simp only [delta] at h
  linear_combination h

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}

def lift (q : Line (k hh)) (n : ι) : ℚ × ℚ :=
  (q.rep.1.val.rep n, q.rep.2.val.rep n)

theorem lift_ne (q : Line (k hh)) : ∀ᶠ n in u, lift q n ≠ 0 := by
  have nz (a : k hh) (h : a ≠ 0) : ∀ᶠ n in u, a.val.rep n ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by
      rw [Ultrafield.mk_rep]
      exact fun e => h (Subtype.ext e))
  by_cases h : q.rep.1 = 0
  · have h₂ : q.rep.2 ≠ 0 := fun he => q.rep_nonzero (Prod.ext h he)
    exact (nz _ h₂).mono fun _ h' he => h' (congrArg Prod.snd he)
  exact (nz _ h).mono fun _ h' he => h' (congrArg Prod.fst he)

theorem distinct {q r : Line (k hh)} (hne : q ≠ r) :
    ∀ᶠ n in u, delta (equation (lift q n)) (equation (lift r n)) ≠ 0 := by
  have hd : delta q.rep r.rep ≠ 0 := fun h => hne
    (by simpa using (equal_iff q.rep_nonzero r.rep_nonzero).mpr h)
  apply Ultrafield.mk_ne_zero.mp
  change Ultrafield.mk (q.rep.2.val.rep * -r.rep.1.val.rep -
    r.rep.2.val.rep * -q.rep.1.val.rep) ≠ 0
  rw [map_sub, map_mul, map_mul, map_neg, map_neg, Ultrafield.mk_rep, Ultrafield.mk_rep,
    Ultrafield.mk_rep, Ultrafield.mk_rep]
  have hv : q.rep.1.val * r.rep.2.val - r.rep.1.val * q.rep.2.val ≠ 0 :=
    fun h => hd (Subtype.ext h)
  convert hv using 1
  ring

/-- One common large set works for every prime, even with an unbounded
change of homogeneous scale. -/
theorem independent (q : Line (k hh)) {v : ι → ℚ × ℚ} {a : Q u} (ha : a ≠ 0)
    (hx : Ultrafield.mk (fun n => (v n).1) = a * q.rep.1.val)
    (hy : Ultrafield.mk (fun n => (v n).2) = a * q.rep.2.val) :
    ∀ᶠ n in u, ∀ p, reduce p (v n) = reduce p (lift q n) := by
  have eq (b : k hh) (w : ι → ℚ) (h : Ultrafield.mk w = a * b.val) :
      ∀ᶠ n in u, w n = a.rep n * b.val.rep n := by
    have e : Ultrafield.mk w = Ultrafield.mk (u := u) (F := fun _ => ℚ) (a.rep * b.val.rep) := by
      rw [map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep, h]
    exact Ultrafield.mk_eq_mk.mp e
  have hn : ∀ᶠ n in u, a.rep n ≠ 0 :=
    Ultrafield.mk_ne_zero.mp (by rw [Ultrafield.mk_rep]; exact ha)
  filter_upwards [hn, eq _ _ hx, eq _ _ hy, lift_ne q] with n h e₁ e₂ ht p
  have hv : v n = a.rep n • lift q n := Prod.ext e₁ e₂
  rw [hv]
  exact reduce_eq p (smul_ne_zero h ht) ht (by
    simp only [delta, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring)

variable [Fintype I] [Nonempty I]

/-- Theorem 3.1 for arbitrary finite sets of points on the projective line.
No choice of a distinguished mark or a common affine chart is required. -/
theorem joint_projective (M : I → Finset (Line (k hh))) (hd : ∀ i, 2 ≤ (M i).card)
    (y : I → Global.L (fun _ => ℚ) hh)
    (hy : AlgebraicIndependent (k hh) (fun i => (y i).val)) :
    ∃ (B : ι → Finset Nat.Primes) (r : ℝ),
      (∀ᶠ n in u, ∀ p, p ∈ B n ↔ ∃ i, ∃ q ∈ M i,
        reduce p ((y i).val.rep n, 1) = reduce p (lift q n)) ∧
      Tendsto (fun n => (∑ p ∈ B n, Real.log (p.val : ℝ)) / H n) u (𝓝 r) ∧
      ∑ i, ((M i).card - 2 : ℝ) * Global.number hh (y i) ≤ r := by
  classical
  let J (i) := Fin ((M i).card - 1)
  let e (i : I) : Option (J i) ≃ (M i) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_option, J, Fintype.card_fin, Fintype.card_coe]
    have := hd i
    omega)
  let : ∀ i, Nonempty (J i) := fun i =>
    ⟨⟨0, by have := hd i; omega⟩⟩
  let P : ι → Marks ℚ J := fun n i j => equation (lift (e i j).val n)
  let X : ι → I → ℚ := fun n i => (y i).val.rep n
  have hx : values u X = (fun i => (y i).val) := funext fun _ => Ultrafield.mk_rep _
  have hp : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b) := by
    intro i j b
    let q := (e i j).val
    apply (mk_mem_small (F := fun _ => ℚ) (hh := hh)).mp
    cases b
    · change Ultrafield.mk (-q.rep.1.val.rep) ∈ k hh
      rw [map_neg, Ultrafield.mk_rep]
      exact (k hh).neg_mem q.rep.1.prop
    change Ultrafield.mk q.rep.2.val.rep ∈ k hh
    rw [Ultrafield.mk_rep]
    exact q.rep.2.prop
  have hm : ∀ᶠ n in u, Separated (P n) := by
    unfold Separated
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun l => ?_
    by_cases h : j = l
    · exact .of_forall fun _ ne => (ne h).elim
    exact (distinct (hh := hh) (q := (e i j).val) (r := (e i l).val)
      (fun he => h ((e i).injective (Subtype.ext he)))).mono fun _ h' _ => h'
  obtain ⟨hr,a,r,ha,ht,hle⟩ := joint (X := X) hh (fun i =>
    Ultrafield.mem_bddHeight.mp (y i).prop) (hx.symm ▸ hy) hp hm
  let B n := if h : Regular (P n) (X n) then (primes_finite h).toFinset else ∅
  refine ⟨B,r,?_,ht.congr' ?_,?_⟩
  · have hn : ∀ᶠ n in u, ∀ i j, lift (e i j).val n ≠ 0 :=
      eventually_all.mpr fun i => eventually_all.mpr fun _ => lift_ne _
    filter_upwards [hr,hn] with n h h' p
    simp only [B,dite_eq_left h,Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hits]
    constructor
    · rintro ⟨i,j,hij⟩
      exact ⟨i, _, (e i j).prop, (hit_iff p (X n i) (h' i j)).mp hij⟩
    rintro ⟨i,q,hq,hq'⟩
    obtain ⟨j,hj⟩ := (e i).surjective ⟨q,hq⟩
    refine ⟨i,j,(hit_iff p (X n i) (h' i j)).mpr ?_⟩
    rw [hj]
    exact hq'
  · filter_upwards [hr] with n h
    simp only [B,dite_eq_left h,radical_eq h]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hle
  have h' := tendsto_nhds_unique (ha i)
    (Global.number_limit hh (x := y i) (Ultrafield.mk_rep _))
  rw [h']
  have he : (M i).card = Fintype.card (J i) + 1 := by
    simpa using (Fintype.card_congr (e i)).symm
  rw [he,Nat.cast_add,Nat.cast_one]
  ring

end VojtaGVF.Marked.PLine
