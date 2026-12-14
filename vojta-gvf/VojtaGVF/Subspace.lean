module

public import VojtaGVF.TangentMod
public import VojtaGVF.Operator
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalCost
import all OAI.NumberTheory.Vojta.Geometry.Counting.Truncation
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Filter Topology Module CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.LogFibre

variable {F : Type} [Field F] [NumberField F] {l n : ℕ}

section Alternating

variable {V : Type} [AddCommGroup V] [Module F V]

omit [NumberField F] in
private lemma samples (b : Basis (Fin n) F V) (q : V [⋀^Fin l]→ₗ[F] F)
    (hq : q ≠ 0) : ∃ k : Fin l → Fin n, q (b ∘ k) ≠ 0 := by
  by_contra! he
  apply hq
  refine AlternatingMap.ext fun x => ?_
  let g := fun (i : Fin l) (j : Fin n) => b.repr (x i) j • b j
  have e : q (fun i => ∑ j, g i j) = ∑ k : Fin l → Fin n, q (fun i => g i (k i)) :=
    q.toMultilinearMap.map_sum (α := fun _ => Fin n) g
  have ex : (fun i => ∑ j, g i j) = x := funext fun i => b.sum_repr (x i)
  rw [ex] at e
  rw [e]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine (q.map_smul_univ (fun i => b.repr (x i) (k i)) (b ∘ k)).trans ?_
  rw [he,smul_zero]

/-- Expansion about a rank-one pole. Two copies of θ give zero by
alternation. Equality forces an integral test containing θ to attain r. -/
theorem pole (w : FinPlace F) (M : V → ℝ) (hM : ∀ c : F, ∀ v, M (c • v) = w.abv c * M v)
    (q : V [⋀^Fin l]→ₗ[F] F) {r : ℝ} (hr : 0 < r)
    (hb : ∀ y, (∀ i, M (y i) ≤ 1) → w.abv (q y) ≤ r)
    (v : Fin l → V) {θ : V} (hθ : M θ ≤ 1) (c : Fin l → ℕ)
    (hc : ∀ i, M ((w.resPrime.val : F) • v i - (c i : F) • θ) ≤ w.abv w.resPrime.val) :
    w.abv (q v) ≤ (w.resPrime.val : ℝ) * r ∧
      (w.abv (q v) = (w.resPrime.val : ℝ) * r →
        ∃ y, (∀ i, M (y i) ≤ 1) ∧ (∃ i, y i = θ) ∧ w.abv (q y) = r) := by
  let p := w.resPrime.val
  have hp : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero
  have hp' : (1 : ℝ) < p := by exact_mod_cast w.resPrime.property.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  let b (i : Fin l) := (p : F)⁻¹ * c i
  let u (i : Fin l) := (p : F)⁻¹ • ((p : F) • v i - (c i : F) • θ)
  have hu (i) : M (u i) ≤ 1 := by
    dsimp only [u]
    rw [hM,map_inv₀]
    exact (inv_mul_le_iff₀ (w.abv.pos hp)).2 (by rw [mul_one]; exact hc i)
  have hbp (i) : w.abv (b i) ≤ p := by
    dsimp only [b,p]
    rw [map_mul,map_inv₀,w.abv_resPrime,inv_inv]
    exact mul_le_of_le_one_right hp0.le
      (w.isNonarchimedean.apply_natCast_le_one (map_zero_le _ 1) (map_one _))
  let Y (i : Fin l) (d : Bool) := if d then θ else u i
  let B (i : Fin l) (d : Bool) := if d then b i else (1 : F)
  let g (i : Fin l) (d : Bool) := B i d • Y i d
  have e : q (fun i => ∑ d, g i d) = ∑ f : Fin l → Bool, q (fun i => g i (f i)) :=
    q.toMultilinearMap.map_sum (α := fun _ => Bool) g
  have ex : (fun i => ∑ d, g i d) = v := by
    ext i
    simp only [Fintype.sum_bool,g,B,Y,ite_true,Bool.false_eq_true,ite_false,one_smul,u,b]
    rw [smul_sub,inv_smul_smul₀ hp,mul_smul,add_sub_cancel]
  rw [ex] at e
  obtain ⟨f,_,hf⟩ := w.isNonarchimedean.finset_image_add_of_nonempty
    (fun f : Fin l → Bool => q (fun i => g i (f i))) Finset.univ_nonempty
  let y := fun i => Y i (f i)
  have hy (i) : M (y i) ≤ 1 := by
    dsimp only [y,Y]
    split
    · exact hθ
    · exact hu i
  have hq : w.abv (q v) ≤ w.abv (∏ i, B i (f i)) * w.abv (q y) := by
    rw [e,← map_mul,← smul_eq_mul,← q.map_smul_univ]
    exact hf
  suffices h : w.abv (q v) < (p : ℝ) * r ∨
      (w.abv (q v) ≤ (p : ℝ) * r ∧ (∃ i, y i = θ) ∧
        (w.abv (q v) = (p : ℝ) * r → w.abv (q y) = r)) by
    rcases h with h|⟨h,i,g⟩
    · exact ⟨h.le,fun h' => (h.ne h').elim⟩
    · exact ⟨h,fun h' => ⟨y,hy,i,g h'⟩⟩
  by_cases h : ∃ i, f i = true
  · obtain ⟨j,hj⟩ := h
    have hθj : y j = θ := ite_eq_left hj
    by_cases h : ∃ i, i ≠ j ∧ f i = true
    · obtain ⟨i,hij,hi⟩ := h
      have hθi : y i = θ := ite_eq_left hi
      rw [q.map_eq_zero_of_eq y (hθi.trans hθj.symm) hij,map_zero,mul_zero] at hq
      exact .inl (hq.trans_lt (mul_pos hp0 hr))
    push Not at h
    have eq : ∏ i, B i (f i) = b j := by
      rw [Finset.prod_eq_single j]
      · exact ite_eq_left hj
      · exact fun i _ hi => ite_eq_right (h i hi)
      · simp
    rw [eq] at hq
    have hlo := hq.trans (mul_le_mul_of_nonneg_right (hbp j) (w.abv.nonneg _))
    refine .inr ⟨hlo.trans (mul_le_mul_of_nonneg_left (hb _ hy) hp0.le),⟨j,hθj⟩,fun hv =>
      (hb _ hy).antisymm ((mul_le_mul_iff_right₀ hp0).mp ?_)⟩
    exact hv.symm.le.trans hlo
  push Not at h
  have eq : ∏ i, B i (f i) = 1 := Finset.prod_eq_one (fun i _ => ite_eq_right (h i))
  rw [eq,map_one,one_mul] at hq
  exact .inl ((hq.trans (hb _ hy)).trans_lt (lt_mul_of_one_lt_left hr hp'))

end Alternating

open logCotangent
open scoped Classical

variable {K I J L : Type} [Field K] [NumberField K] [Fintype I] [Fintype J] [Fintype L] {X : Scheme.{0}}
  {π : X ⟶ Sp K} {D : Set X} {P : X.Line}
  {a : J → X.Raw} {s : I → (logCotangent π D).Raw}
  {t : L → (logCotangent π D).Hom P.toMod} {x : X.pt F}
  {R : ReductionModel π} {w : FinPlace F} {U : Cover π D n}
  {θ ψ : Tangent π D x} {q : Tangent π D x [⋀^Fin l]→ₗ[F] F}

/-- The contraction of a primitive Plücker vector with θ has nonzero
reduction. We test its coefficients by evaluation on integral vectors.
For l=1 there are no other arguments. -/
def Visible (a : J → X.Raw) (s : I → (logCotangent π D).Raw)
    (t : L → (logCotangent π D).Hom P.toMod) (x : X.pt F) (w : FinPlace F)
    (q : Tangent π D x [⋀^Fin l]→ₗ[F] F) (θ : Tangent π D x) : Prop :=
  ∃ y, (∀ i, norm a s x (.fin w) (y i) ≤ 1) ∧ (∃ i, y i = θ) ∧
    w.abv (q y) = exteriorNorm a t x (.fin w) q

/-- Only primes where the full sum of residues is seen contribute. -/
def Detects (R : ReductionModel π) (D : Set X) (a : J → X.Raw)
    (s : I → (logCotangent π D).Raw) (t : L → (logCotangent π D).Hom P.toMod)
    (U : Cover π D n) (x : X.pt F) (w : FinPlace F)
    (q : Tangent π D x [⋀^Fin l]→ₗ[F] F) : Prop :=
  R.contact D x w ∧ ∃ θ, EulerLift R D a s U x w θ ∧ Visible a s t x w q θ

private lemma away_small (he : EulerLift R D a s U x w θ)
    (hw : w.e < w.resPrime.val) (hn : ¬ R.contact D x w) :
    norm a s x (.fin w) θ < 1 := by
  obtain ⟨i,_,hg,hi,_⟩ := he.2.2
  rw [hi,size,peak]
  obtain ⟨j,hj⟩ := largest_eq (fun j : Option (Fin n) =>
    j.elim 0 (fun k => w.abv (θ (test π D (U.m i k) x.support))))
  refine hj.trans_lt ?_
  rcases j with _|j
  · exact zero_lt_one
  have hu : w.abv (x.eval (raw (U.m i j))) = 1 :=
    (hg.1 j).eq_or_lt.resolve_right (fun h => hn (hg.2.mpr ⟨j,h⟩))
  have hv := he.reduction hw (hi.integral j)
  rw [Descent.ord_unit hu,Int.cast_zero,sub_zero,map_mul,Descent.e_unit _ hw,one_mul] at hv
  exact hv

omit [NumberField K] in
private lemma integral_prod (y : Fin l → Tangent π D x)
    (hy : ∀ i, norm a s x (.fin w) (y i) ≤ 1) :
    ∏ i, norm a s x (.fin w) (y i) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg ..) (fun i _ => hy i)

omit [NumberField K] in
private lemma strict_prod (y : Fin l → Tangent π D x) {j : Fin l}
    (hy : ∀ i, i ≠ j → norm a s x (.fin w) (y i) ≤ 1)
    (hj : norm a s x (.fin w) (y j) < 1) :
    ∏ i, norm a s x (.fin w) (y i) < 1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (mul_le_of_le_one_right (norm_nonneg ..)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg ..) (fun i hi => hy i
      (Finset.mem_erase.mp hi).1))).trans_lt hj

omit [NumberField K] in
private lemma updated {y : Fin l → Tangent π D x} {j : Fin l}
    (hy : ∀ i, norm a s x (.fin w) (y i) ≤ 1) (z : Tangent π D x) (i : Fin l) (h : i ≠ j) :
    norm a s x (.fin w) (Function.update y j z i) ≤ 1 := by
  rw [Function.update_of_ne h]
  exact hy i

section GoodPrime

variable (hr : 0 < exteriorNorm a t x (.fin w) q)
  (hb : ∀ y, w.abv (q y) ≤ exteriorNorm a t x (.fin w) q *
    ∏ j, norm a s x (.fin w) (y j))

include hr hb

omit [NumberField K] in
private lemma replace (h : Visible a s t x w q θ) (hψ : norm a s x (.fin w) ψ ≤ 1)
    (he : norm a s x (.fin w) (θ - ψ) < 1) : Visible a s t x w q ψ := by
  obtain ⟨y,hy,⟨j,hj⟩,hs⟩ := h
  let y' := Function.update y j ψ
  have hψ' : y' j = ψ := Function.update_self ..
  have hy' (i) : norm a s x (.fin w) (y' i) ≤ 1 := by
    rcases eq_or_ne i j with rfl|hi
    · rwa [hψ']
    · exact updated hy ψ i hi
  refine ⟨y',hy',⟨j,hψ'⟩,(le_trans (hb _) (mul_le_of_le_one_right hr.le
    (integral_prod _ hy'))).antisymm ?_⟩
  have hlt := (hb _).trans_lt (mul_lt_of_lt_one_right hr
    (strict_prod _ (updated (j := j) hy (θ - ψ)) (by rw [Function.update_self]; exact he)))
  rw [q.map_update_sub,← hj,Function.update_eq_self] at hlt
  have hna := w.isNonarchimedean (q y - q y') (q y')
  rw [sub_add_cancel,hs] at hna
  exact (le_max_iff.mp hna).resolve_left hlt.not_ge

omit [NumberField K] in
private lemma unit (h : Visible a s t x w q θ) : ¬norm a s x (.fin w) θ < 1 := by
  obtain ⟨y,hy,⟨j,rfl⟩,hs⟩ := h
  exact fun h => hs.not_lt ((hb y).trans_lt (mul_lt_of_lt_one_right hr
    (strict_prod y (fun i _ => hy i) h)))

/-- At a good prime the test can use any Euler lift.
A place off the boundary automatically contributes zero. -/
theorem detects_iff (hw : w.e < w.resPrime.val) (hθ : EulerLift R D a s U x w θ) :
    Detects R D a s t U x w q ↔ Visible a s t x w q θ := by
  constructor
  · rintro ⟨_,ψ,hψ,hv⟩
    obtain ⟨i,_,_,hi,_⟩ := hθ.2.2
    apply replace hr hb hv hθ.2.1
    refine (hψ.1.unique U hθ.1 hi).trans_lt ?_
    rw [w.abv_resPrime]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast w.resPrime.property.one_lt)
  · exact fun h => ⟨by_contra fun hn => unit hr hb h (away_small hθ hw hn),θ,hθ,h⟩

end GoodPrime

omit [NumberField K] in
theorem visible_line {q : Tangent π D x [⋀^Fin 1]→ₗ[F] F}
    (hθ : norm a s x (.fin w) θ ≤ 1) :
    Visible a s t x w q θ ↔ w.abv (q (fun _ => θ)) = exteriorNorm a t x (.fin w) q := by
  constructor
  · rintro ⟨y,_,⟨j,rfl⟩,h⟩
    rwa [show (fun _ => y j) = y from funext fun i => congrArg y (Subsingleton.elim j i)]
  · exact fun h => ⟨_,fun _ => hθ,⟨0,rfl⟩,h⟩

/-- Each detected place contributes one step. At infinity this
auxiliary function records the (separate) archimedean error. -/
private def localTerm (N : ℕ) (A : ℝ) (test : FinPlace F → Prop) : Place F → ℝ
  | .inf _ => A
  | .fin v => if N < v.resPrime.val ∧ test v then step v.place else 0

/-- The truncated count with detection. No multiplicity factor. -/
def detectedCount (N : ℕ) (test : FinPlace F → Prop) : ℝ :=
  (∑ᶠ w, if N < (w : FinPlace F).resPrime.val ∧ test w
    then Real.log (w.asIdeal.absNorm : ℝ) else 0) / finrank ℚ F

private lemma localTerm_fin (N : ℕ) (A : ℝ) {test : FinPlace F → Prop}
    (he : {w | test w}.Finite) :
    Function.HasFiniteSupport (fun v : Place F => v.weight * localTerm N A test v) := by
  apply eventually_cofinite.mp
  apply Place.eventually_iff_fin.mpr
  filter_upwards [show {w | test w}ᶜ ∈ cofinite by simpa [mem_cofinite] using he] with w hw
  rw [localTerm,ite_eq_right (fun h => hw h.2),mul_zero]

private lemma localTerm_sum (N : ℕ) (A : ℝ) {test : FinPlace F → Prop}
    (he : {w | test w}.Finite) :
    (∑ᶠ v : Place F, v.weight * localTerm N A test v) = A + detectedCount N test := by
  rw [Place.finsum_split (localTerm_fin _ _ he)]
  simp only [localTerm,← Finset.sum_mul,Place.sum_weight_inf,one_mul,
    detectedCount,div_eq_mul_inv,finsum_mul]
  congr 1
  refine finsum_congr fun w => ?_
  split
  · rw [← div_eq_mul_inv]; exact weight_mul_step w
  · rw [zero_mul,mul_zero]

private lemma in_value_group {B : Type} [Fintype B] (v : Place F) (u : B → F) :
    ∃ d, v.abv d = peak v u := by
  obtain ⟨i,hi⟩ := largest_eq (fun i : Option B => i.elim 0 (fun j => v.abv (u j)))
  rw [peak,hi]
  rcases i with _|i
  · exact ⟨0,map_zero _⟩
  · exact ⟨u i,rfl⟩

omit [NumberField K] in
private lemma exterior_value (a : J → X.Raw) (t : L → (logCotangent π D).Hom P.toMod)
    (x : X.pt F) (v : Place F) (q : Tangent π D x [⋀^Fin l]→ₗ[F] F) :
    ∃ d, v.abv d = exteriorNorm a t x v q := by
  obtain ⟨d,hd⟩ := in_value_group v (fun f => q (formAt t x ∘ f))
  obtain ⟨e,he⟩ := in_value_group v (x.eval ∘ a)
  exact ⟨d / e ^ l,by rw [map_div₀,map_pow,hd,he]; rfl⟩

private lemma round {d : F} {r : ℝ} (hd : d ≠ 0) (hr : 0 < r) (hv : ∃ z, w.abv z = r)
    (h : w.abv d < (w.resPrime.val : ℝ) * r) :
    Real.log (w.abv d) ≤ Real.log r + ram w.place := by
  obtain ⟨z,rfl⟩ := hv
  rw [add_comm,← sub_le_iff_le_add,← Real.log_div (w.abv.pos hd).ne' hr.ne',← map_div₀]
  apply round_ram (v := w.place)
  apply Real.log_lt_log
  · change 0 < w.abv (d / z)
    rw [map_div₀]
    exact div_pos (w.abv.pos hd) hr
  · change w.abv (d / z) < w.resPrime.val
    rw [map_div₀]
    exact (div_lt_iff₀ hr).mpr h

variable {b : Basis (Fin n) F (Tangent π D x)} {N S : ℕ} {T : ℝ} {C : PlaceBound}

private lemma good_bound (hb : ShortBasis R D a s U x S T b)
    (hN : N ≤ S) (hw : S < w.resPrime.val) (k : Fin l → Fin n)
    (hd : q (b ∘ k) ≠ 0) (hr : 0 < exteriorNorm a t x (.fin w) q)
    (ho : ∀ y, w.abv (q y) ≤ exteriorNorm a t x (.fin w) q *
      ∏ j, norm a s x (.fin w) (y j)) :
    Real.log (w.abv (q (b ∘ k))) ≤ Real.log (exteriorNorm a t x (.fin w) q) + ram w.place +
      localTerm N (l*T) (fun z => Detects R D a s t U x z q) (.fin w) := by
  obtain ⟨c,hc⟩ := hb.good
  obtain ⟨he,θ,hθ,hp⟩ := hc w hw
  have h₀ := @pole F _ _ l (Tangent π D x) inferInstance inferInstance w (norm a s x (.fin w))
  obtain ⟨hle,heq⟩ := @h₀ (norm_smul a s x (.fin w))
    q _ hr (fun y hy => (ho y).trans (mul_le_of_le_one_right hr.le (integral_prod _ hy)))
    (b ∘ k) θ hθ.2.1 (fun i => (c (k i) w.resPrime).val) (fun i => (hp (k i)).2)
  rw [localTerm]
  split
  · rw [add_assoc,ram_add_step,add_comm]
    have hpr : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.property.pos
    rw [← Real.log_mul hpr.ne' hr.ne']
    exact Real.log_le_log (w.abv.pos hd) hle
  · rename_i hn
    rw [add_zero]
    apply round (w := w) hd hr (exterior_value a t x (.fin w) q)
    exact hle.lt_of_ne (fun h => hn ⟨hN.trans_lt hw,(detects_iff hr ho he hθ).mpr (heq h)⟩)

omit [NumberField K] in
private lemma positive {v : Place F} {d C' : ℝ} {y : Fin l → Tangent π D x}
    (h : q y ≠ 0) (ho : v.abv (q y) ≤ Real.exp C' * d * ∏ j, norm a s x v (y j)) :
    0 < d := by
  by_contra! hn
  exact (v.abv.pos h).not_ge (ho.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn)
    (Finset.prod_nonneg fun _ _ => norm_nonneg ..)))

private lemma place_bound (hb : ShortBasis R D a s U x S T b)
    (hN : N ≤ S) (hC : Sufficient C S) (k : Fin l → Fin n) (hd : q (b ∘ k) ≠ 0) (v : Place F)
    (ho : ∀ y, v.abv (q y) ≤ Real.exp (C v.base) * exteriorNorm a t x v q *
      ∏ j, norm a s x v (y j)) :
    Real.log (v.abv (q (b ∘ k))) ≤ C v.base + Real.log (exteriorNorm a t x v q) + ram v +
      localTerm N (l*T) (fun z => Detects R D a s t U x z q) v := by
  have hr := positive (v := v) (a := a) (s := s) hd (ho _)
  have hl {A : ℝ} (hy : ∏ j, norm a s x v ((b ∘ k) j) ≤ Real.exp A) :
      Real.log (v.abv (q (b ∘ k))) ≤ C v.base + Real.log (exteriorNorm a t x v q) + A := by
    have he := Real.exp_pos (C v.base)
    have h := Real.log_le_log (v.abv.pos hd)
      ((ho _).trans (mul_le_mul_of_nonneg_left hy (mul_pos he hr).le))
    rwa [Real.log_mul (mul_pos he hr).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul
      he.ne' hr.ne',Real.log_exp] at h
  cases v with
  | inf u =>
    rw [localTerm]
    apply le_trans (hl _)
    · exact add_le_add_left (le_add_of_nonneg_right (ram_nonneg _)) _
    · have h := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun j _ => norm_nonneg (a := a) (s := s) x (.inf u) ((b ∘ k) j))
        (fun j _ => hb.infinite u (k j))
      simpa only [Real.exp_nat_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  | fin w =>
    rcases le_or_gt w.resPrime.val S with h|h
    · have hi := hl (A := 0) (by rw [Real.exp_zero]; exact integral_prod _ (fun j => hb.excluded w h (k j)))
      rw [add_zero] at hi
      refine hi.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (ram_nonneg _)) ?_)
      rw [localTerm]
      split
      · exact step_nonneg _
      · exact le_rfl
    · have he : C (Place.fin w).base = 0 := hC.1 _ h
      simp only [he,Real.exp_zero,one_mul,zero_add] at ho ⊢
      exact good_bound hb hN h k hd hr ho

private lemma sum_all (N : ℕ) (A : ℝ) {test : FinPlace F → Prop}
    (he : {w | test w}.Finite) {r : Place F → ℝ}
    (hr : Function.HasFiniteSupport (fun v => Real.log (r v))) (d : F) (C : PlaceBound)
    (h : ∀ v : Place F, Real.log (v.abv d) ≤ C v.base + Real.log (r v) +
      ram v + localTerm N A test v) :
    -(∑ᶠ v, v.weight * Real.log (r v)) ≤ Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F +
      detectedCount N test + ((∑ᶠ p, C p) + A) := by
  have h₀ : Function.HasFiniteSupport (fun v : Place F => v.weight * Real.log (v.abv d)) :=
    (Place.hasFiniteSupport_log d).mul_right _
  have h₁ : Function.HasFiniteSupport (fun v : Place F => v.weight * C v.base) :=
    (Place.hasFiniteSupport_base C.hasFiniteSupport).mul_right _
  have h₂ : Function.HasFiniteSupport (fun v : Place F => v.weight * Real.log (r v)) :=
    hr.mul_right _
  have h₃ : Function.HasFiniteSupport (fun v : Place F => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  have ht := localTerm_fin N A he
  have hle := finsum_le_finsum h₀ (((h₁.add h₂).add h₃).add ht)
    (fun v => by simp only [Pi.add_apply,← mul_add]; exact mul_le_mul_of_nonneg_left (h v) v.weight_pos.le)
  erw [Place.product_formula,finsum_add_distrib ((h₁.add h₂).add h₃) ht,
    finsum_add_distrib (h₁.add h₂) h₃,finsum_add_distrib h₁ h₂,localTerm_sum _ _ he,
    Place.weighted_base F C.hasFiniteSupport] at hle
  linarith only [hle,ram_sum_le (K := F)]

omit [NumberField K] in
private lemma inputs_ne {v : Place F} (hr : 0 < exteriorNorm a t x v q) :
    (fun f => q (formAt t x ∘ f)) ≠ 0 := by
  intro he
  rw [exteriorNorm,wedgeNorm,he] at hr
  have h : peak v (0 : (Fin l → L) → F) = 0 :=
    le_antisymm (peak_le le_rfl (fun i => (map_zero v.abv).le)) (peak_nonneg ..)
  rw [h,zero_div] at hr
  exact lt_irrefl _ hr

private lemma stage_bound (ha : P.Generates a) (hD : IsClosed D) (hx : x.support ∉ D)
    (hb : ShortBasis R D a s U x S T b) (hN : N ≤ S) (hC : Sufficient C S)
    (hq : q ≠ 0) (ho : ∀ (v : Place F) y, v.abv (q y) ≤ Real.exp (C v.base) *
      exteriorNorm a t x v q * ∏ j, norm a s x v (y j)) :
    -(∑ᶠ v, v.weight * Real.log (exteriorNorm a t x v q)) ≤
      Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F +
      detectedCount N (fun z => Detects R D a s t U x z q) + ((∑ᶠ p, C p) + l*T) := by
  obtain ⟨k,hk⟩ := samples b q hq
  let v : Place F := .inf Classical.ofNonempty
  have hr := positive (v := v) (a := a) (s := s) hk (ho v _)
  refine sum_all N (l*T) ?_ (finite_wedge (l := l) (generators_ne ha x) (inputs_ne hr))
    _ C (fun w => place_bound hb hN hC k hk w (ho w))
  exact (R.finite_contact centerSpec hD x hx).subset (fun _ h => h.1)

omit [NumberField K] in
/-- A primitive generator exists over the given field itself. -/
theorem normalizer (hq : q ≠ 0)
    (ho : ∀ y, w.abv (q y) ≤ exteriorNorm a t x (.fin w) q *
      ∏ j, norm a s x (.fin w) (y j)) :
    ∃ d : F, d ≠ 0 ∧ w.abv d = exteriorNorm a t x (.fin w) q := by
  obtain ⟨d,hd⟩ := exterior_value a t x (.fin w) q
  refine ⟨d,fun h => hq (AlternatingMap.ext fun y => ?_),hd⟩
  rw [h,map_zero] at hd
  have hv := ho y
  rw [← hd,zero_mul] at hv
  by_contra hne
  exact (w.abv.pos hne).not_ge hv

section Residues
open IsLocalRing

variable {i : U.A} {q : Tangent π D x [⋀^Fin 1]→ₗ[F] F}
  (hi : Isometric a s x w (U.m i))
  (ho : ∀ y, w.abv (q y) ≤ exteriorNorm a t x (.fin w) q *
    ∏ j, norm a s x (.fin w) (y j))

omit [NumberField F] in
private lemma one_form {V : Type} [AddCommGroup V] [Module F V]
    (Q : V [⋀^Fin 1]→ₗ[F] F) :
    ∃ f : V →ₗ[F] F, ∀ v, f v = Q (fun _ => v) := by
  refine ⟨Q.toMultilinearMap.toLinearMap 0 0, fun v => congrArg Q (funext fun j => ?_)⟩
  change Function.update (0 : Fin 1 → V) 0 v j = v
  rw [Subsingleton.elim j 0,Function.update_self]

include hi ho in
omit [NumberField K] in
private lemma normalized (snc : SNC π D) (hc : ChartAt π D (U.m i) x.support)
    {d : F} (h : w.abv d = exteriorNorm a t x (.fin w) q) :
    ∃ u : Fin n → Tame.integers w, ∀ y : Tangent π D x,
      q (fun _ => y) / d = ∑ j, y (test π D (U.m i j) x.support) * (u j : F) := by
  obtain ⟨b,hb⟩ := hc.basis snc
  let e : Basis (Fin n) F (Tangent π D x) :=
    (Pi.basisFun F _).map (coordinates x.evalOs b).symm
  have he (y : Tangent π D x) (j) : e.repr y j = y (test π D (U.m i j) x.support) := by
    rw [← hb]
    simp only [e,Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_symm,Pi.basisFun_repr]
    rfl
  have hb' (j) : norm a s x (.fin w) (e j) ≤ 1 := by
    rw [hi]
    refine peak_le zero_le_one fun k => ?_
    rw [frame,← he,Basis.repr_self,Finsupp.single_apply]
    split
    · rw [map_one]
    · rw [map_zero]; exact zero_le_one
  have hu (j) : q (fun _ => e j) / d ∈ Tame.integers w := by
    rw [Tame.mem,map_div₀]
    rcases (w.abv.nonneg d).eq_or_lt with hd|hd
    · rw [← hd,div_zero]; exact zero_le_one
    have hq := ho (fun _ => e j)
    rw [← h,Fin.prod_univ_one] at hq
    rw [div_le_iff₀ hd,one_mul]
    exact hq.trans (mul_le_of_le_one_right hd.le (hb' j))
  obtain ⟨f,hf⟩ := @one_form F _ (Tangent π D x) inferInstance inferInstance q
  refine ⟨fun j => ⟨_,hu j⟩, fun y => ?_⟩
  have ht := congrArg f (e.sum_repr y)
  rw [map_sum] at ht
  simp only [map_smul,smul_eq_mul,he] at ht
  simp only [hf] at ht
  rw [← ht, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => mul_div_assoc ..

include hi ho in
/-- In any isometric dlog frame, detection of a line is nonvanishing
of the *sum* of its normalized coefficients times contact orders in
the residue field. This retains cancellation at crossing points. -/
theorem weighted_residues (snc : SNC π D) (hc : ChartAt π D (U.m i) x.support)
    (hw : w.e < w.resPrime.val) (hθ : EulerLift R D a s U x w θ)
    {d : F} (hd : d ≠ 0) (h : w.abv d = exteriorNorm a t x (.fin w) q) :
    ∃ u : Fin n → Tame.integers w,
      (∀ y : Tangent π D x, q (fun _ => y) / d =
        ∑ j, y (test π D (U.m i j) x.support) * (u j : F)) ∧
      (Detects R D a s t U x w q ↔
        ∑ j, (Descent.ord w (x.eval (raw (U.m i j))) : ResidueField (Tame.integers w)) *
          IsLocalRing.residue (Tame.integers w) (u j) ≠ 0) := by
  obtain ⟨u,hu⟩ := normalized hi ho snc hc h
  refine ⟨u,hu,?_⟩
  let v : integral a s x w := ⟨θ,hθ.2.1⟩
  have hv : EulerClass R D a s U x w (reduce v) := ⟨v,hθ,rfl⟩
  let b := ∑ j, coeff hi v j * u j
  have hb : (b : F) = q (fun _ => θ) / d := by
    rw [hu]
    exact (map_sum (Tame.integers w).subtype _ _)
  have he : (w.e : ResidueField (Tame.integers w)) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ w.resPrime.val]
    exact Nat.not_dvd_of_pos_of_lt w.e_pos hw
  have hr : (w.e : ResidueField (Tame.integers w)) * IsLocalRing.residue (Tame.integers w) b =
      ∑ j, (Descent.ord w (x.eval (raw (U.m i j))) : ResidueField (Tame.integers w)) *
        IsLocalRing.residue (Tame.integers w) (u j) := by
    dsimp only [b]
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,← mul_assoc,← hv.orders hw hi,modCoordinates_apply,residueMap_apply]
  have hp := w.abv.pos hd
  have hq := ho (fun _ => θ)
  rw [Fin.prod_univ_one] at hq
  have hle := hq.trans (mul_le_of_le_one_right (hp.trans_eq h).le hθ.2.1)
  rw [detects_iff (hp.trans_eq h) ho hw hθ,visible_line hθ.2.1,← hr,
    Ne,mul_eq_zero,or_iff_right he,Tame.small,hb,map_div₀,div_lt_iff₀ hp,one_mul,h,
    not_lt]
  exact ⟨fun e => e.ge,fun e => hle.antisymm e⟩

end Residues

section Sequence

variable [IsIntegral X] [IsProper π]
  {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  {x : ∀ i, X.pt (E i)} {r : ℕ}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
  (hd : ∀ i, finrank ℚ (E i) ≤ r) (snc : SNC π D)
  (R : ReductionModel π) (ha : P.Generates a) (hs : System (logCotangent π D) P s)
  (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤)
  {H : ι → ℝ} (hh : Tendsto H u atTop) {B : X.Line} (hB : Big B)
  {g : X → ℝ} (wg : IsWeil B g) (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i)

include hx hd snc ha hs ht hh hB wg hg

/-- Uniform in all nonzero alternating forms of a given degree.
In particular this applies to a line, or a determinant of a subspace,
chosen separately at each index. The degree bound only enters through
the short basis theorem. -/
theorem moving (l N : ℕ) :
    ∃ (n : ℕ) (U : Cover π D n) (A : ι → ℝ),
      Tendsto (fun i => A i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, ∀ q : Tangent π D (x i) [⋀^Fin l]→ₗ[E i] E i, q ≠ 0 →
        -(∑ᶠ v, v.weight * Real.log (exteriorNorm a t (x i) v q)) ≤
          Real.log |(NumberField.discr (E i) : ℝ)| / finrank ℚ (E i) +
          detectedCount N (fun z => Detects R D a s t U (x i) z q) + A i := by
  have := snc.smooth
  obtain ⟨d,hd'⟩ := constRdim π
  obtain ⟨C,hC⟩ := operator_bound π l (logCotangent.vb snc hd') ha hs ht
  obtain ⟨m,hm⟩ := sufficiently_large C
  obtain ⟨n,_,U,S,hS,T,hT,h⟩ := short_tangent hx hd snc R ha hs hh hB wg hg (max N m)
  refine ⟨n,U,fun i => (∑ᶠ p, C p) + l*T i,?_,?_⟩
  · simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using
      (tendsto_const_nhds (x := ∑ᶠ p, C p) |>.div_atTop hh).add (hT.const_mul (l : ℝ))
  filter_upwards [h] with i hi q hq
  obtain ⟨hx,_,b,hb⟩ := hi
  exact stage_bound ha snc.isClosed hx hb ((le_max_left ..).trans hS)
    (hm S ((le_max_right ..).trans hS)) hq (fun v => hC _ v q)

end Sequence
end VojtaGVF.LogFibre
