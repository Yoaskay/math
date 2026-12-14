module

public import VojtaGVF.CancelledPole
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.MovingLine

section BoundedLine
open Filter Topology MeasureTheory Module KaehlerDifferential
open Adelic Sequences Joint Projective Cotangent

variable {ι I J K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  (hh : Tendsto H u atTop) (B : Basis I K Ω[K⁄ℚ])
  {x : J → I → K} {X Y : J → I → ι → ℚ}

local notation "L" => Global.L (Rational ι) hh

theorem bounded (ψ : K →+* L) {t : I → L} {q : J → I → L}
    (hx : ∀ j i, x j i ≠ 0) (ht : t ≠ 0)
    (h : ∀ j, coords B (x j) ψ (q j) = t)
    (hX : ∀ j i, Ultrafield.mk (X j i) = (ψ (x j i)).val)
    (hY : ∀ j i, Ultrafield.mk (Y j i) = (q j i).val)
    (sel : ι → Place ℚ → J) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in u, lineDegree (sel n) (atIndex Y n) ≤
      count (sel n) (atIndex X n) (atIndex Y n) + ε * H n := by
  let s := Sum.elim t (fun p : J × I => q p.1 p.2)
  let a := fun p : J × I => x p.1 p.2
  obtain ⟨F,hF,hs,f,hf,m,p,hm,hp'⟩ :=
    enlarge_with ψ a (Set.range s) (Set.finite_range _)
  let := f.toAlgebra
  let φ := (Ultrafield.bddHeight hh).subtype.comp F.val.toRingHom
  let T (i) : F := ⟨t i, hs (Set.mem_range_self (f := s) (.inl i))⟩
  let Q (j i) : F := ⟨q j i, hs (Set.mem_range_self (f := s) (.inr (j,i)))⟩
  have hn : T ≠ 0 := by
    intro h'
    exact ht (funext fun i => congrArg F.val (congrFun h' i))
  have he (j) : coords B (x j) (algebraMap K F) (Q j) = T := by
    funext i
    apply F.val.injective
    change F.val (coords B (x j) f (Q j) i) = t i
    rw [← h j,coords,coords,map_sum]
    simp only [map_mul,hf,Q]
    rfl
  have := countableField F
  obtain ⟨A,jac⟩ := measuredLimit Switching.rational
    u H (Rational ι) φ hh (fun b => Ultrafield.mem_bddHeight.mp b.val.property)
  have hv (b : K) : (ψ b).val = φ (algebraMap K F b) := congrArg Subtype.val (hf b).symm
  have pin : Pins A m (fun p : J × I => algebraMap K F (x p.1 p.2)) :=
    pins A (r := p) (X := fun j => (ψ (a j)).val.rep) hm
      (fun j => (Ultrafield.mk_rep _).trans (hv (a j))) hp'
  obtain ⟨r,hr,hl⟩ := integral A B sel jac hx hn he pin
    (fun j i => (hX j i).trans (hv _)) (Y := Y) (fun j i => hY j i)
  filter_upwards [hl.eventually_const_lt ((neg_neg_of_pos hp).trans_le hr),
    hh.eventually (eventually_gt_atTop 0)] with n hl' hpos
  rw [lt_div_iff₀ hpos] at hl'
  linarith only [hl']

end BoundedLine

section ChangeOfFrame
open Function Filter Topology MeasureTheory Module KaehlerDifferential
open Adelic Sequences Joint Projective Cotangent

variable {ι I J K : Type} [Field K] [CharZero K]
  [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  (hh : Tendsto H u atTop) (B : Basis I K Ω[K⁄ℚ])
  {x : J → I → K} {X Y : J → I → ι → ℚ}

local notation "L" => Global.L (Rational ι) hh
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

/-- Include card(I) times the entries to pay for the ordinary triangle
inequality at infinity using the same bound at every place. -/
def entries {k : Type} [Field k] (a : J → I → I → k) : Bool × J × I × I → k :=
  fun p => if p.1 then Fintype.card I * a p.2.1 p.2.2.1 p.2.2.2 else a p.2.1 p.2.2.1 p.2.2.2

omit [Fintype J] in
private lemma entries_pos (a : J → I → I → ℚ) {r : I → ℚ} {q : J → I → ℚ} (hr : r ≠ 0)
    (h : ∀ j i, r i = ∑ k, q j k * a j k i) (j : J) : entries a ≠ 0 := by
  intro hz
  apply hr
  ext i
  rw [h j i]
  exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun hz (false,j,k,i))

private lemma local_compare (w : Place ℚ) (a : J → I → I → ℚ) {r : I → ℚ} {q : J → I → ℚ}
    (hr : r ≠ 0) (h : ∀ j i, r i = ∑ k, q j k * a j k i) (j : J) :
    logMax w.abv r ≤ logMax w.abv (q j) + logMax w.abv (entries a) := by
  have : Nonempty I := (Function.ne_iff.mp hr).nonempty
  have hq : q j ≠ 0 := by
    intro hz
    apply hr
    ext i
    simp [h j,hz]
  have h₁ := pos w.abv hq
  have h₂ := pos w.abv (entries_pos a hr h j)
  change Real.log (normMax w.abv r) ≤ Real.log (normMax w.abv (q j)) +
    Real.log (normMax w.abv (entries a))
  rw [← Real.log_mul h₁.ne' h₂.ne',Real.log_le_log_iff (pos w.abv hr) (mul_pos h₁ h₂)]
  refine ciSup_le fun i => ?_
  rw [h j i]
  cases w with
  | fin w =>
    refine (w.isNonarchimedean.apply_sum_le_sup Finset.univ_nonempty).trans
      (Finset.sup'_le _ _ fun k _ => ?_)
    rw [map_mul]
    exact mul_le_mul (Stage.upper _ (q j) k) (Stage.upper _ (entries a) (false,j,k,i))
      (w.abv.nonneg _) h₁.le
  | inf w =>
    have h₀ : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    refine ((Place.inf w).abv.sum_le _ _).trans ?_
    rw [← mul_div_cancel₀ (normMax (Place.inf w).abv (q j) * normMax (Place.inf w).abv (entries a)) h₀.ne']
    rw [← nsmul_eq_mul,← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [Finset.card_univ,le_div_iff₀ h₀,map_mul,mul_assoc]
    refine mul_le_mul (Stage.upper _ (q j) k) ?_
      (mul_nonneg ((Place.inf w).abv.nonneg _) h₀.le) h₁.le
    have he := Stage.upper (Place.inf w).abv (entries a) (true,j,k,i)
    simp only [entries,ite_true,map_mul,Place.abv_inf] at he
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (w.map_natCast _).ge ((Place.inf w).abv.nonneg _)).trans he

lemma height_sum (r : I → ℚ) : projectiveHeight r = ∑ᶠ w : Place ℚ, logMax w.abv r := by
  rw [projectiveHeight_eq (Set.finite_range _),Place.logHeight_eq _ (Set.finite_range _)]
  simp only [Place.rat_weight,one_mul,logMax]

lemma finite_log (q : J → I → ℚ) (s : Place ℚ → J) :
    HasFiniteSupport (fun w => logMax w.abv (q (s w))) := by
  refine eventually_cofinite.mp ?_
  filter_upwards [eventually_all.mpr (fun j => Stage.log_finite (q j))] with w hw
  exact hw (s w)

/-- Quantitative projective boundedness criterion. -/
theorem compare (a : J → I → I → ℚ) {r : I → ℚ} {q : J → I → ℚ}
    (hr : r ≠ 0) (h : ∀ j i, r i = ∑ k, q j k * a j k i) (s : Place ℚ → J) :
    projectiveHeight r + lineDegree s q ≤ projectiveHeight (entries a) := by
  have hf := finite_log q s
  have hg := eventually_cofinite.mp (Stage.log_finite (entries a))
  have hl := finsum_le_finsum (eventually_cofinite.mp (Stage.log_finite r)) (hf.add hg)
    (fun w => local_compare w a hr h (s w))
  simp only [Pi.add_apply] at hl
  rw [finsum_add_distrib hf hg,← height_sum,← height_sum] at hl
  unfold lineDegree
  linarith only [hl]

end ChangeOfFrame

section ScaleLine
open Function Filter Topology MeasureTheory Module KaehlerDifferential
open Adelic Sequences Joint Projective Cotangent

variable {ι I J K : Type} [Field K] [CharZero K]
  [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  (hh : Tendsto H u atTop) (B : Basis I K Ω[K⁄ℚ])
  {x : J → I → K} {X Y : J → I → ι → ℚ}

local notation "L" => Global.L (Rational ι) hh
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

variable {c : ℚ} {r : I → ℚ} {q : J → I → ℚ} (s : Place ℚ → J)

private lemma norm_div (w : Place ℚ) (hc : c ≠ 0) (hr : r ≠ 0) :
    normMax w.abv (fun i => r i / c) = normMax w.abv r / w.abv c := by
  have : Nonempty I := (Function.ne_iff.mp hr).nonempty
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.abv (r i))
  refine le_antisymm (ciSup_le fun k => ?_) ?_
  · rw [map_div₀]
    exact div_le_div_of_nonneg_right (Stage.upper _ _ _) (w.abv.pos hc).le
  · have h := Stage.upper w.abv (fun i => r i / c) i
    rw [map_div₀,hi] at h
    exact h

lemma fee_div (w : Place ℚ) (x : I → ℚ) (hc : c ≠ 0) (hr : r ≠ 0) :
    fee w x (fun i => r i / c) = fee w x r := by
  have hp := w.abv.pos hc
  have he : Detect w x (fun i => r i / c) ↔ Detect w x r := by
    have hh : residue (order w ∘ x) (fun i => r i / c) = residue (order w ∘ x) r / c := by
      simp [residue,Finset.sum_div,mul_div_assoc]
    rw [Detect,Detect,hh,norm_div w hc hr,map_div₀,div_pos_iff_of_pos_right hp,div_left_inj' hp.ne']
  unfold fee
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (he.mp h₁)).elim
  · exact (h₁ (he.mpr h₂)).elim
  · rfl

omit [Fintype J] in
lemma count_div (x : J → I → ℚ) (hc : c ≠ 0) (hq : ∀ j, q j ≠ 0) :
    count s x (fun j i => q j i / c) = count s x q :=
  finsum_congr fun w => fee_div w _ hc (hq _)

lemma degree_div (hc : c ≠ 0) (hq : ∀ j, q j ≠ 0) :
    lineDegree s (fun j i => q j i / c) = lineDegree s q := by
  have h (w : Place ℚ) : logMax w.abv (fun i => q (s w) i / c) =
      logMax w.abv (q (s w)) - Real.log (w.abv c) := by
    change Real.log (normMax w.abv _) = _
    rw [norm_div w hc (hq _),Real.log_div (pos _ (hq _)).ne' (w.abv.pos hc).ne']
    rfl
  have p := Place.product_formula c
  simp only [Place.rat_weight,one_mul] at p
  simp only [lineDegree,h,finsum_sub_distrib (finite_log q s) (Place.hasFiniteSupport_log c),p,sub_zero]

omit [Fintype J] in
lemma count_nonneg (x q : J → I → ℚ) : 0 ≤ count s x q :=
  finsum_nonneg fun _ => fee_nonneg ..

end ScaleLine

section Frames
open Function Filter Topology MeasureTheory Module KaehlerDifferential
open Adelic Sequences Joint Projective Cotangent

variable {ι I J K : Type} [Field K] [CharZero K]
  [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  (hh : Tendsto H u atTop) (B : Basis I K Ω[K⁄ℚ])
  {x : J → I → K} {X Y : J → I → ι → ℚ}

local notation "L" => Global.L (Rational ι) hh
open scoped Matrix
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

variable (D : J → Basis I K Ω[K⁄ℚ]) (ψ : K →+* Global.L (Rational ι) hh)
  {P : ι → J → Matrix I I ℚ}
local notation "U" => Ultrafield.mk (u := u) (F := Rational ι)

/-- At stage n, P n j takes fixed cotangent coordinates to chart j. -/
def Represents (P : ι → J → Matrix I I ℚ) : Prop :=
  ∀ j i k, U (fun n => P n j i k) = (ψ ((D j).toMatrix B i k)).val

def back (n : ι) (j : J) : Matrix I I ℚ :=
  Matrix.of fun i k => (ψ (B.toMatrix (D j) i k)).val.rep n

omit [Fintype I] [Fintype J] in
lemma back_eq (j : J) (i k : I) :
    U (fun n => back hh B D ψ n j i k) = (ψ (B.toMatrix (D j) i k)).val :=
  Ultrafield.mk_rep _

def costVector (C : J → Matrix I I ℚ) := entries (fun j k i => C j i k)

private lemma commutes (f : ι → I → ℚ) :
    U (fun n => ∑ i, f n i) = ∑ i, U (fun n => f n i) := by
  have he : (fun n => ∑ i, f n i) = ∑ i, (fun n => f n i) := by
    funext n
    simp [Finset.sum_apply]
  rw [he,map_sum]

theorem inverse [DecidableEq I] (hP : Represents hh B D ψ P) :
    ∀ᶠ n in u, ∀ j, back hh B D ψ n j * P n j = 1 := by
  let f := (Ultrafield.bddHeight hh).subtype.comp ψ
  have h (j : J) (i k : I) :
      U (fun n => (back hh B D ψ n j * P n j) i k) =
        U (fun _ => (1 : Matrix I I ℚ) i k) := by
    have he : f ((B.toMatrix (D j) * (D j).toMatrix B) i k) =
        U (fun _ => (1 : Matrix I I ℚ) i k) := by
      rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]
      by_cases h : i = k
      · simp [Matrix.one_apply,h,show (fun _ : ι => (1 : ℚ)) = (1 : ι → ℚ) from rfl]
      · simp [h,show (fun _ : ι => (0 : ℚ)) = (0 : ι → ℚ) from rfl]
    rw [← he,Matrix.mul_apply,map_sum]
    simp_rw [Matrix.mul_apply]
    rw [commutes (u := u) (fun n l => back hh B D ψ n j i l * P n j l k)]
    refine Finset.sum_congr rfl fun l _ => ?_
    change U ((fun n => back hh B D ψ n j i l) * (fun n => P n j l k)) = _
    rw [map_mul,back_eq,hP,map_mul]
    rfl
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun i =>
    eventually_all.mpr fun k => Ultrafield.mk_eq_mk.mp (h j i k)] with n hn j
  exact Matrix.ext (hn j)

lemma back_bound :
    ∃ C, ∀ᶠ n in u, projectiveHeight (costVector (back hh B D ψ n)) ≤ C * H n := by
  let b := entries (fun j k i => ψ (B.toMatrix (D j) i k))
  have he : ∀ p, U (fun n => costVector (back hh B D ψ n) p) = (b p).val := by
    rintro ⟨_|_,j,k,i⟩
    · exact back_eq hh B D ψ j i k
    · change U ((Fintype.card I : ι → ℚ) * (fun n => back hh B D ψ n j i k)) =
        (Ultrafield.bddHeight hh).subtype ((Fintype.card I : L) * ψ (B.toMatrix (D j) i k))
      rw [map_mul,map_natCast,back_eq,map_mul,map_natCast]
      rfl
  have hl := Global.represented hh (x := b) (X := fun n => costVector (back hh B D ψ n)) he
  refine ⟨Global.raw hh b + 1,?_⟩
  filter_upwards [hl.eventually_lt_const (lt_add_one _),hh.eventually
    (eventually_gt_atTop 0)] with n hn hp
  exact ((div_lt_iff₀ hp).mp hn).le

def transform {F : Type} [Field F] (P : J → Matrix I I F) (t : I → F) (j : J) := P j *ᵥ t

omit [Fintype J] in
lemma transform_eval (hd : ∀ j i, D j i = dlog ℚ (x j i)) (t : I → L) (j : J) :
    coords B (x j) ψ (transform (fun j => ((D j).toMatrix B).map ψ) t j) = t := by
  classical
  have he : (B.toMatrix (D j)).map ψ * ((D j).toMatrix B).map ψ = 1 := by
    rw [← Matrix.map_mul,Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have e := Matrix.mulVec_mulVec t ((B.toMatrix (D j)).map ψ) (((D j).toMatrix B).map ψ)
  rw [he,Matrix.one_mulVec] at e
  refine Eq.trans ?_ e
  funext i
  rw [coords,Matrix.mulVec_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  simp only [Matrix.row_apply,Matrix.map_apply,Basis.toMatrix_apply,hd,transform]

omit [Fintype J] in
lemma transform_rep (hP : Represents hh B D ψ P) {t : I → L} {T : ι → I → ℚ}
    (ht : ∀ i, U (fun n => T n i) = (t i).val) (j : J) (k : I) :
    U (fun n => transform (P n) (T n) j k) =
      (transform (fun j => ((D j).toMatrix B).map ψ) t j k).val := by
  change U (fun n => ∑ i, P n j k i * T n i) =
    (Ultrafield.bddHeight hh).subtype (∑ i, ψ ((D j).toMatrix B k i) * t i)
  rw [commutes (u := u) (fun n i => P n j k i * T n i),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change U ((fun n => P n j k i) * (fun n => T n i)) = _
  rw [map_mul,hP,ht,map_mul]
  rfl

end Frames

section MovingLine
open Function Filter Topology MeasureTheory Module KaehlerDifferential
open Adelic Sequences Joint Projective Cotangent

variable {ι I J K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  (hh : Tendsto H u atTop) (B : Basis I K Ω[K⁄ℚ])
  {x : J → I → K} {X Y : J → I → ι → ℚ}

local notation "L" => Global.L (Rational ι) hh
open scoped Matrix
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

variable (D : J → Basis I K Ω[K⁄ℚ]) (ψ : K →+* Global.L (Rational ι) hh)
  {P : ι → J → Matrix I I ℚ}
local notation "U" => Ultrafield.mk (u := u) (F := Rational ι)

omit [Fintype J] in
lemma left_inverse [DecidableEq I] {C P : J → Matrix I I ℚ} (h : ∀ j, C j * P j = 1)
    (r : I → ℚ) (j : J) (i : I) : r i = ∑ k, transform P r j k * C j i k := by
  have e : (C j *ᵥ (P j *ᵥ r)) = r := by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  conv_lhs => rw [← e]
  rw [Matrix.mulVec_apply,dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [Fintype J] in
lemma frame_ne [DecidableEq I] {C P : J → Matrix I I ℚ} (h : ∀ j, C j * P j = 1)
    {r : I → ℚ} (hr : r ≠ 0) (j : J) : transform P r j ≠ 0 := by
  intro hz
  apply hr
  ext i
  rw [left_inverse h r j]
  simp [hz]

omit [Algebra.EssFiniteType ℚ K] in
private lemma normalize {r : ι → I → ℚ} {i : I}
    (h : ∀ᶠ n in u, r n i ≠ 0 ∧ projectiveHeight (r n) ≤
      projectiveHeight (costVector (back hh B D ψ n))) :
    ∃ t : I → L, t ≠ 0 ∧ ∀ k, U (fun n => r n k / r n i) = (t k).val := by
  obtain ⟨C,hC⟩ := back_bound hh B D ψ
  have ht (k) : U (fun n => r n k / r n i) ∈ Ultrafield.bddHeight hh := by
    refine Ultrafield.mk_mem_bddHeight.mpr ⟨C,?_⟩
    filter_upwards [h,hC] with n hn hn'
    have he := height_le_affineHeight (Set.finite_range (fun k => r n k / r n i)) k
    rw [affineHeight_ratios (Set.finite_range _) hn.1] at he
    exact he.trans (hn.2.trans hn')
  refine ⟨fun k => ⟨_,ht k⟩,fun hz => ?_,fun _ => rfl⟩
  have hn : U (fun n => r n i / r n i) ≠ 0 :=
    Ultrafield.mk_ne_zero.mpr (h.mono fun _ hn => div_ne_zero hn.1 hn.1)
  exact hn (congrArg Subtype.val (congrFun hz i))

/-- The moving-line inequality of §7 in dlog frames. No boundedness
condition on the sequence of lines, and no restriction on the choice of
chart (it may depend on the place, the point and the line). -/
theorem uniform [Nonempty J]
    (hd : ∀ j i, D j i = dlog ℚ (x j i)) (hx : ∀ j i, x j i ≠ 0)
    (hP : Represents hh B D ψ P)
    (hX : ∀ j i, Ultrafield.mk (X j i) = (ψ (x j i)).val)
    {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in u, ∀ (s : Place ℚ → J) (r : I → ℚ), r ≠ 0 →
      lineDegree s (transform (P n) r) ≤
        count s (atIndex X n) (transform (P n) r) + ε * H n := by
  classical
  by_contra hb
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at hb
  push Not at hb
  obtain ⟨S,hS,h⟩ := eventually_iff_exists_mem.mp hb
  choose g y hy hy' using fun n : S => h n n.property
  let s n := if e : n ∈ S then g ⟨n,e⟩ else (fun _ => Classical.arbitrary J)
  let r n := if e : n ∈ S then y ⟨n,e⟩ else 0
  have bad : ∀ᶠ n in u, r n ≠ 0 ∧
      count (s n) (atIndex X n) (transform (P n) (r n)) + ε * H n <
        lineDegree (s n) (transform (P n) (r n)) := by
    filter_upwards [hS] with n hn
    simp only [r,s,dite_eq_left hn]
    exact ⟨hy _,hy' _⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp
    (bad.mono fun _ hn => Function.ne_iff.mp hn.1)
  have inv := inverse hh B D ψ hP
  obtain ⟨t,ht,he⟩ := normalize hh B D ψ (r := r) (i := i) (by
    filter_upwards [inv,bad,hi,hh.eventually (eventually_gt_atTop 0)] with n hn hb' hi' hpos
    refine ⟨hi',?_⟩
    have hf := compare (fun j k i => back hh B D ψ n j i k) hb'.1
      (left_inverse hn (r n)) (s n)
    have hd' := (add_nonneg (count_nonneg _ _ _) (mul_pos hp hpos).le).trans hb'.2.le
    exact (le_add_of_nonneg_right hd').trans hf)
  let T n k := r n k / r n i
  have hg := bounded hh B ψ hx ht (transform_eval hh B D ψ hd t) hX
    (Y := fun j k n => transform (P n) (T n) j k)
    (transform_rep hh B D ψ hP (T := T) he) s hp
  obtain ⟨n,hn,hb',hi',hg'⟩ := (inv.and (bad.and (hi.and hg))).exists
  have eq : atIndex (fun j k n => transform (P n) (T n) j k) n =
      fun j k => transform (P n) (r n) j k / r n i := by
    have he' : T n = (r n i)⁻¹ • r n := by ext; simp [T,div_eq_inv_mul]
    funext j k
    simp [atIndex,transform,he',Matrix.mulVec_smul,div_eq_inv_mul]
  rw [eq,degree_div _ hi' (frame_ne hn hb'.1), count_div _ _ hi' (frame_ne hn hb'.1)] at hg'
  exact hb'.2.not_ge hg'

end MovingLine

end VojtaGVF.MovingLine
