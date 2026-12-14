module

public import VojtaGVF.Endpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Words over the moving coefficient field. The construction of shears
adapts OAI's Switch.CoordinateChanges to the generators of §4.
-/

@[expose] public section
noncomputable section
open Function Polynomial Module KaehlerDifferential
namespace VojtaGVF.Bonus
variable {M K I : Type} [Field M] [Field K] [Algebra M K] [CharZero K]
  [Fintype I] [DecidableEq I] {x y z : I → K} {n m : ℕ} {i j : I}

private lemma change_det (hx : IsTranscendenceBasis M x) (i : I) (s : Finset I)
    (hi : i ∉ s) :
    ordinary hx (fun k => if k = i then (x i)⁻¹ else if k ∈ s then x k / x i else x k) =
      -1 / (x i) ^ (2 + s.card) := by
  let y := fun k => if k = i then (x i)⁻¹ else if k ∈ s then x k / x i else x k
  have off (a b : I) (ha : a ≠ i) (hab : a ≠ b) : part hx a (y b) = 0 := by
    simp only [y]
    split_ifs <;> simp [Derivation.leibniz_inv,Derivation.leibniz_div,part_y,ha.symm,hab.symm]
  let A : Matrix I I K := Matrix.of fun a b => part hx a (y b)
  have h : ordinary hx y = ∏ a, part hx a (y a) := by
    change A.det = ∏ i, A i i
    rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm I)]
    · simp
    · intro σ _ hσ
      suffices (∏ a, A (σ a) a) = 0 by rw [this,smul_zero]
      by_contra hn
      have he (a) := Finset.prod_ne_zero_iff.mp hn a (Finset.mem_univ _)
      have h₀ : σ i = i := of_not_not fun g => he i (off _ _ g g)
      apply hσ
      ext a
      by_cases h : a = i
      · subst a; exact h₀
      exact of_not_not fun g => he a (off _ _ ((σ.injective.ne h).trans_eq h₀) g)
    · simp
  rw [h,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hv : (∏ a ∈ Finset.univ.erase i, part hx a (y a)) = ((x i)⁻¹)^s.card := by
    have h₀ : s ⊆ Finset.univ.erase i :=
      fun a ha => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ ha),Finset.mem_univ _⟩
    rw [← Finset.prod_const,← Finset.inter_eq_right.mpr h₀,← Finset.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro a ha
    have hne := (Finset.mem_erase.mp ha).1
    dsimp only [y]
    rw [ite_eq_right hne]
    split
    · simp [Derivation.leibniz_div,part_y,hne.symm,smul_eq_mul]
      field_simp [hx.1.ne_zero]
    · simp [part_y]
  rw [hv,show y i = (x i)⁻¹ from ite_eq_left rfl,Derivation.leibniz_inv,part_y]
  simp [smul_eq_mul,div_eq_mul_inv,inv_pow,pow_add,mul_comm]

/-- The stored multiplier is the ordinary Jacobian, including for a
projective chart acting on any chosen subset. -/
theorem Generator.det (hx : IsTranscendenceBasis M x) {d : K} (h : Generator M x y d n) :
    ordinary hx y = d ∧ d ≠ 0 := by
  cases h with
  | similarity i e c hc =>
    refine ⟨?_,(_root_.map_ne_zero _).mpr hc⟩
    simp [ordinary_update,homothety,Derivation.leibniz,Derivation.map_algebraMap,part_y]
  | change i s hi =>
    exact ⟨change_det hx i s hi,div_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (pow_ne_zero _ (hx.1.ne_zero i))⟩
  | monic i p hp hn hc =>
    obtain ⟨q,rfl⟩ : ∃ q : Polynomial (rest M x i), q.map (algebraMap _ K) = p :=
      (mem_map_range (algebraMap (rest M x i) K)).mpr fun t => ⟨⟨_,hc t⟩,rfl⟩
    have hq := monic_of_injective (f := algebraMap (rest M x i) K) Subtype.val_injective hp
    rw [hq.natDegree_map] at hn
    have nt : Transcendental (rest M x i) (x i) :=
      hx.1.transcendental_adjoin (s := {k | k ≠ i}) (by simp)
    rw [ordinary_update,derivative_map,eval_map_algebraMap,eval_map_algebraMap,chain,
      part_y,ite_eq_left rfl,mul_one]
    exact ⟨rfl,fun h => (Nat.ne_of_gt (by omega : 0 < q.natDegree))
      (derivative_eq_zero.mp ((transcendental_iff_injective.mp nt) (h.trans (map_zero _).symm)))⟩

/-- A word in the stated generators, all of level strictly less than n.
The empty word is allowed. -/
inductive Word (M : Type) [Field M] [Algebra M K] (n : ℕ) : (I → K) → (I → K) → Prop
  | refl (x : I → K) : Word M n x x
  | step {x y : I → K} {m : ℕ} {d : K} :
      Generator M x y d m → m < n → Word M n x y
  | trans {x y z : I → K} : Word M n x y → Word M n y z → Word M n x z

namespace Word

theorem basis (h : Word M n x y) (hx : IsTranscendenceBasis M x) :
    IsTranscendenceBasis M y := by
  induction h with
  | refl => exact hx
  | step g _ =>
    obtain ⟨e,h⟩ := g.det hx
    exact (basis_iff hx).mpr (e.trans_ne h)
  | trans _ _ ih jh => exact jh (ih hx)

omit [Fintype I] [CharZero K] in
lemma mono (h : Word M n x y) (hn : n ≤ m) : Word M m x y := by
  induction h with
  | refl => exact .refl _
  | step g h => exact .step g (h.trans_le hn)
  | trans _ _ ih jh => exact .trans ih jh

omit [Fintype I] in
lemma translate (x : I → K) (i : I) (c : M) :
    Word M 2 x (update x i (x i + algebraMap M K c)) := by
  have : CharZero M := CharZero.of_module K
  have a := Word.step (Generator.similarity (M := M) (x := x) i 0 (-1)
    (neg_ne_zero.mpr one_ne_zero)) (show 1 < 2 by decide)
  have b := a.trans (Word.step (Generator.similarity i (c/2) (-1)
    (neg_ne_zero.mpr one_ne_zero)) (by decide))
  have e : homothety (c/2) (-1) (homothety (0 : M) (-1) (x i)) = x i + algebraMap M K c := by
    unfold homothety
    rw [map_div₀,map_ofNat,map_zero,map_neg,map_one]
    ring
  simpa only [update_self,update_idem,e] using b

section Scale
variable (M)
omit [Fintype I] [CharZero K]

lemma invert (x : I → K) (j : I) : Word M 2 x (update x j (x j)⁻¹) := by
  have h := Word.step (Generator.change (M := M) (x := x) j ∅ (by simp))
    (show 1 < 2 by decide)
  convert h using 1
  ext k
  by_cases e : k = j
  · simp [e]
  · simp [e,update_of_ne]

lemma pair (x : I → K) (h : i ≠ j) :
    Word M 2 x (update (update x j (x j)⁻¹) i (x i / x j)) := by
  have a := Word.step (Generator.change (M := M) (x := x) j {i} (by simpa using h.symm))
    (show 1 < 2 by decide)
  convert a using 1
  ext k
  by_cases e : k = j
  · simp [e,h.symm,update_of_ne]
  by_cases f : k = i
  · simp [f,h]
  · simp [e,f,update_of_ne]

lemma divide (x : I → K) (h : i ≠ j) :
    Word M 2 x (update x i (x i / x j)) := by
  have a := (pair M x h).trans (invert M _ j)
  simpa only [update_of_ne h.symm,update_self,inv_inv,update_comm h,update_idem,update_eq_self] using a

lemma multiply (x : I → K) (h : i ≠ j) :
    Word M 2 x (update x i (x i * x j)) := by
  have a := (invert M x j).trans (pair M _ h)
  simpa only [update_of_ne h,update_self,inv_inv,div_inv_eq_mul,update_idem,update_eq_self] using a

end Scale

omit [Fintype I] in
lemma factor_step (x : I → K) (h : i ≠ j) (c : M) :
    Word M 2 x (update x i (x i * (x j - algebraMap M K c))) := by
  have a := ((translate x j (-c)).trans (multiply M _ h)).trans (translate _ j c)
  simpa [update_of_ne,h,h.symm,update_comm h,sub_eq_add_neg] using a

omit [Fintype I] in
lemma scale (x : I → K) (h : i ≠ j) (m : ℕ) :
    Word M 2 x (update x i (factor (x j) m * x i)) := by
  have pow (k : ℕ) : Word M 2 x (update x i (x i * (x j)^k)) := by
    induction k with
    | zero => simpa using Word.refl (M := M) (n := 2) x
    | succ k ih =>
      simpa [update_of_ne h.symm,pow_succ,mul_assoc] using ih.trans (multiply M _ h)
  have a := ((pow m).trans (factor_step _ h (2:M))).trans (factor_step _ h (2:M))
  rw [show factor (x j) m * x i =
    x i * (x j)^m * (x j - algebraMap M K 2) * (x j - algebraMap M K 2) by
      rw [map_ofNat]; unfold factor; ring]
  simpa only [update_self,update_of_ne h.symm,update_idem] using a

/-- Conjugating a translation by multiplication gives the induction
step for an arbitrary monomial in the remaining coordinates. -/
lemma shear (hx : IsTranscendenceBasis M x) {r : K} (hr : r ∈ rest M x i) :
    Word M 2 x (update x i (x i + r)) := by
  let u (z : I → K) (j : {j // j ≠ i}) := z j
  have hu (z : I → K) (v : K) : u (update z i v) = u z :=
    funext fun j => update_of_ne j.prop _ _
  rw [rest,Set.image_eq_range,Algebra.adjoin_range_eq_range_aeval] at hr
  obtain ⟨p,rfl⟩ : ∃ p, MvPolynomial.aeval (R := M) (u x) p = r := hr
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => rw [MvPolynomial.aeval_C]; exact translate x i c
  | add p q ih jh =>
    have h := ih hx
    simpa only [map_add,hu,update_self,add_assoc,update_idem] using h.trans (jh (h.basis hx))
  | mul_X p j ih =>
    have h := divide M x j.prop.symm
    have a := h.trans (ih (h.basis hx))
    rw [map_mul,MvPolynomial.aeval_X]
    simpa only [hu,update_self,update_of_ne j.prop,update_idem,add_mul,
      div_mul_cancel₀ _ (hx.1.ne_zero j)] using a.trans (multiply M _ j.prop.symm)

lemma monic (hx : IsTranscendenceBasis M x) (i : I) (q : K[X])
    (hq : q.Monic) (hp : 1 ≤ q.natDegree) (hc : ∀ j, q.coeff j ∈ rest M x i)
    (hn : q.natDegree < n) :
    Word M n x (update x i (q.eval (x i))) := by
  rcases hp.eq_or_lt with h|h
  · rw [hq.eq_X_add_C h.symm]
    simpa using (shear hx (hc 0)).mono (by omega : 2 ≤ n)
  exact .step (.monic i q hq h hc) hn

end Word

/-- Terminal separated coordinates; polynomials already suffice here. -/
def Separated (M : Type) [Field M] [Algebra M K] (x f : I → K) : Prop :=
  ∀ i, ∃ p : M[X], f i = aeval (x i) p

/-- A certificate from the finite list of Lemma 4.2 is a genuine word,
with levels strictly smaller than the one being eliminated. -/
theorem Lower.generated (hy : IsTranscendenceBasis M y) {f : I → K} {b : K}
    (h : Lower M n y f b) :
    ∃ z, Word M n y z ∧ Separated M z f := by
  cases h with
  | sep i c q =>
    refine ⟨y,.refl _,fun k => ?_⟩
    by_cases he : k = i
    · subst k
      exact ⟨q,update_self ..⟩
    exact ⟨X - C (c k),by simp [update_of_ne he,shifted]⟩
  | critical i j hij m g hg hp hd =>
    let z := update y i (factor (y j) m * y i)
    let q := g.map (algebraMap (rest M y i) K)
    have hq : q.Monic := hg.map _
    have hdeg : q.natDegree = g.natDegree := hg.natDegree_map _
    have hs : Word M n y z := (Word.scale y hij m).mono (by omega)
    have he : rest M z i = rest M y i :=
      congrArg (Algebra.adjoin M) (Set.image_congr (fun _ h => update_of_ne h _ _))
    have hc (k) : q.coeff k ∈ rest M z i := by
      unfold q
      rw [he,coeff_map]
      exact (g.coeff k).property
    have hw := hs.trans (Word.monic (hs.basis hy) i q hq (by omega) hc (by omega))
    dsimp only [q,z] at hw
    rw [update_self,update_idem,eval_map_algebraMap] at hw
    exact ⟨_,hw,fun _ => ⟨X,by rw [aeval_X]⟩⟩

end VojtaGVF.Bonus
