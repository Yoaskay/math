module

public import VojtaGVF.Bonus
public import VojtaGVF.MarkedLocal
public import OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Module Polynomial KaehlerDifferential Function
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Switch

namespace VojtaGVF.Bonus

variable {I M K : Type} [Field M] [Field K] [Algebra M K]
  [Fintype I] [DecidableEq I]

/-- Coefficients polynomial in the other coordinates. -/
def rest (M : Type) [Field M] [Algebra M K] (y : I → K) (i : I) : Subalgebra M K :=
  Algebra.adjoin M (y '' {k | k ≠ i})

def shifted (y : I → K) (c : I → M) (i : I) := y i - algebraMap M K (c i)

def complement (y : I → K) (i : I) :=
  ∏ k ∈ Finset.univ.erase i, (y k)⁻¹

def factor (t : K) (m : ℕ) := t ^ m * (t - 2) ^ 2

/-- The actual auxiliary coordinates and their claimed log Jacobian.
The first case is separated. In the second, scaling by t^m(t−2)^2
uses only linear factors in the parameter and one then applies a
monic polynomial of positive degree strictly less than n. Degree one
is simply addition of a polynomial in the other variables. -/
inductive Lower (M : Type) [Field M] [Algebra M K] (n : ℕ) (y : I → K) :
    (I → K) → K → Prop
  | sep (i : I) (c : I → M) (q : M[X]) :
      Lower M n y (update (shifted y c) i (aeval (y i) q))
        ((aeval (y i) q.derivative / aeval (y i) q) * complement (shifted y c) i)
  | critical (i j : I) (hij : i ≠ j) (m : ℕ) (g : Polynomial (rest M y i))
      (hg : g.Monic) (hpos : 0 < g.natDegree) (hdeg : g.natDegree < n) :
      Lower M n y (update y i (aeval (factor (y j) m * y i) g))
        (factor (y j) m * aeval (factor (y j) m * y i) g.derivative /
          aeval (factor (y j) m * y i) g * complement y i)

def menu (M : Type) [Field M] [Algebra M K] (n : ℕ) (y : I → K) : Set K :=
  {b | b ≠ 0 ∧ ∃ f, Lower M n y f b}

section Jacobians
variable [CharZero K] {y : I → K} (hy : IsTranscendenceBasis M y)

private lemma det_replace (i : I) (z : Ω[K⁄M]) :
    (kaehlerBasis hy).det (update (kaehlerBasis hy) i z) =
      (kaehlerBasis hy).coord i z := by
  let b := kaehlerBasis hy
  suffices b.det.toMultilinearMap.toLinearMap b i = b.coord i from DFunLike.congr_fun this z
  apply b.ext
  intro j
  rw [MultilinearMap.toLinearMap_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases he : j = i
  · subst j
    simp [b.det_self]
  rw [ite_eq_right he]
  exact b.det.map_eq_zero_of_eq _ (i := j) (j := i)
    (by rw [update_of_ne he,update_self]) he

def part (i : I) := ((kaehlerBasis hy).coord i).compDer (D M K)

omit [Fintype I] in
lemma part_y (i j : I) : part hy i (y j) = if j = i then 1 else 0 := by
  change (kaehlerBasis hy).coord i (D M K (y j)) = _
  rw [← kaehlerBasis_apply hy,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

private lemma jac (i : I) (v : I → K) (h : ∀ j, D M K (v j) = D M K (y j)) (z : K) :
    Marked.relative hy (update v i z) = part hy i z / z * complement v i := by
  let b := kaehlerBasis hy
  have hd : (fun j => D M K (update v i z j)) = update b i (D M K z) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    dsimp only [b]
    rw [update_of_ne hj,update_of_ne hj,h,kaehlerBasis_apply]
  change b.det (fun j => (update v i z j)⁻¹ • D M K (update v i z j)) = _
  rw [show (fun j => (update v i z j)⁻¹ • D M K (update v i z j)) =
      (fun j => (update v i z j)⁻¹ • update b i (D M K z) j) from by rw [← hd]]
  rw [b.det.map_smul_univ,smul_eq_mul,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),update_self]
  have he : (∏ j ∈ Finset.univ.erase i, (update v i z j)⁻¹) = complement v i := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  dsimp only [b]
  rw [he,det_replace]
  change _ = (kaehlerBasis hy).coord i (D M K z) / z * _
  rw [div_eq_mul_inv]
  ac_rfl

omit [Fintype I] in
lemma part_rest (i : I) {z : K} (hz : z ∈ rest M y i) : part hy i z = 0 := by
  change z ∈ Algebra.adjoin M _ at hz
  induction hz using Algebra.adjoin_induction with
  | mem _ he =>
    obtain ⟨j,hj,rfl⟩ := he
    rw [part_y,ite_eq_right hj]
  | algebraMap c => exact Derivation.map_algebraMap ..
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | mul _ _ _ _ ha hb => rw [Derivation.leibniz,ha,hb,smul_zero,smul_zero,zero_add]

omit [Fintype I] in
lemma chain (i : I) (z : K) (g : Polynomial (rest M y i)) :
    part hy i (aeval z g) = aeval z g.derivative * part hy i z := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,derivative_add,map_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul,derivative_X_pow,aeval_mul,aeval_C,
      Derivation.leibniz,part_rest hy i (z := algebraMap (rest M y i) K a) a.property]
    simp only [map_mul,map_pow,aeval_C,aeval_X,map_natCast,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul]
    ring

/-- Both types of helper actually compute the proposed Jacobian. In
particular the differential of the scale factor does not contribute. -/
theorem Lower.jacobian {n : ℕ} {f : I → K} {b : K} (h : Lower M n y f b) :
    Marked.relative hy f = b := by
  cases h with
  | sep i c q =>
    have hc (j : I) : D M K (shifted y c j) = D M K (y j) := by
      rw [shifted,map_sub,Derivation.map_algebraMap,sub_zero]
    rw [jac hy i _ hc,Derivation.map_aeval,part_y,ite_eq_left rfl,smul_eq_mul,mul_one]
  | critical i j hij m g hg hp hd =>
    have hs : part hy i (factor (y j) m) = 0 := by
      apply part_rest
      have hj : y j ∈ rest M y i := Algebra.subset_adjoin ⟨j,hij.symm,rfl⟩
      exact mul_mem (pow_mem hj _) (pow_mem (sub_mem hj (ofNat_mem _ _)) _)
    rw [jac hy i _ (fun _ => rfl), chain,Derivation.leibniz,hs,part_y,
        ite_eq_left rfl,smul_zero,add_zero,smul_eq_mul,mul_one,mul_comm _ (factor _ _)]

theorem jacobians {n : ℕ} {b : K} (hb : b ∈ menu M n y) :
    ∃ f : I → K, Lower M n y f b ∧ Marked.relative hy f = b ∧ ∀ i, f i ≠ 0 := by
  obtain ⟨h,f,hf⟩ := hb
  refine ⟨f,hf,hf.jacobian hy,fun i hi => h ?_⟩
  rw [← hf.jacobian hy]
  exact (kaehlerBasis hy).det.map_coord_zero i (by simp [hi])

end Jacobians

section Certificates

variable {O : ValuationSubring K} {y : I → K} {i j : I} {n : ℕ} {d : K}

lemma reward {b : K} {f : I → K} (h : Lower M n y f b) (hb : 1 < O.valuation (d * b)) :
    ∃ j ∈ menu M n y, 1 < O.valuation (d * j) := by
  refine ⟨b,⟨?_,f,h⟩,hb⟩
  rintro rfl
  simp at hb

lemma others_le (O : ValuationSubring K) (i : I) (hy : ∀ k, k ≠ i → y k ≠ 0)
    (ha : ∀ k, k ≠ i → y k ∈ O) : 1 ≤ O.valuation (complement y i) := by
  rw [complement,map_prod]
  refine Finset.one_le_prod fun k hk => ?_
  have h := (Finset.mem_erase.mp hk).1
  rw [map_inv₀,one_le_inv₀ (O.valuation.pos_iff.mpr (hy k h)),O.valuation_le_one_iff]
  exact ha k h

/-- A strict gain can be in the parameter slot even when the transformed
i-th coordinate has acquired a pole. -/
lemma gain (hij : i ≠ j) (c : I → M) (hy : AlgebraicIndependent M y)
    (hint : ∀ k, k ≠ i → k ≠ j → shifted y c k ∈ O)
    (hcomp : O.valuation (shifted y c i) ≤ O.valuation d)
    (q : M[X]) (h₀ : aeval (y j) q ≠ 0)
    (hq : O.valuation (aeval (y j) q) < O.valuation (aeval (y j) q.derivative)) :
    ∃ b ∈ menu M n y, 1 < O.valuation (d * b) := by
  have hn (k) : shifted y c k ≠ 0 := sub_ne_zero.mpr fun he =>
    hy.transcendental k (he.symm ▸ isAlgebraic_algebraMap (c k))
  have hd : 1 ≤ O.valuation (d * complement (shifted y c) j) := by
    rw [complement,← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
      ⟨hij,Finset.mem_univ i⟩), ← mul_assoc, ← div_eq_mul_inv,map_mul,map_prod,map_div₀]
    refine one_le_mul_of_one_le_of_one_le
      ((one_le_div₀ (O.valuation.pos_iff.mpr (hn i))).mpr hcomp)
      (Finset.one_le_prod fun k hk => ?_)
    obtain ⟨hki,hkj⟩ := Finset.mem_erase.mp hk
    rw [map_inv₀,one_le_inv₀ (O.valuation.pos_iff.mpr (hn k)),O.valuation_le_one_iff]
    exact hint k hki (Finset.mem_erase.mp hkj).1
  apply reward (.sep j c q)
  rw [mul_left_comm,mul_comm _ (d * _),map_mul,map_div₀]
  exact lt_of_lt_of_le ((one_lt_div₀ (O.valuation.pos_iff.mpr h₀)).mpr hq)
    (le_mul_of_one_le_left' hd)

end Certificates

section Elementary

variable {O : ValuationSubring K} {x : K} [CharZero K]

omit [CharZero K] in
lemma unit_constant (hM : ∀ c, algebraMap M K c ∈ O) {c : M} (hc : c ≠ 0) :
    O.valuation (algebraMap M K c) = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff _).mpr (hM c))
  have h := (O.valuation_le_one_iff _).mpr (hM c⁻¹)
  rwa [map_inv₀,map_inv₀,inv_le_one₀ (O.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr hc))] at h

omit [CharZero K] in
lemma constant_ring {S : Subalgebra M K}
    (h : ∀ a ∈ S, a ∈ O) (p : Polynomial S) (hx : x ∈ O) : aeval x p ∈ O := by
  let A : Subalgebra S K := ⟨O.toSubsemiring,fun a => h _ a.property⟩
  exact Algebra.adjoin_singleton_le (S := A) hx (aeval_mem_adjoin_singleton _ x)

omit [Fintype I] [DecidableEq I] in
/-- A denominator or zero of a multiplier. Use the first successive
derivative whose value is strictly larger than the preceding one. -/
lemma parameter (hM : ∀ c, algebraMap M K c ∈ O) (hx : Transcendental M x)
    (p : M[X]) (hp : aeval x p ≠ 0) (hv : O.valuation (aeval x p) < 1) :
    ∃ q : M[X], aeval x q ≠ 0 ∧
      O.valuation (aeval x q) < O.valuation (aeval x q.derivative) := by
  have : CharZero M := CharZero.of_module K
  by_cases hn : p.natDegree = 0
  · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hn
    rw [aeval_C] at hp hv
    exact (hv.ne (unit_constant hM ((_root_.map_ne_zero _).mp hp))).elim
  rcases lt_or_ge (O.valuation (aeval x p)) (O.valuation (aeval x p.derivative)) with h|h
  · exact ⟨p,hp,h⟩
  exact parameter hM hx p.derivative (fun h' =>
    hx ⟨_,derivative_ne_zero.mpr hn,h'⟩) (h.trans_lt hv)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hn

/-- Level one in the OAI language only permits separated helpers. -/
lemma rational_helper [CharZero M] (y : I → K) (i : I) {b : K}
    (hb : b ∈ helpers 1 y) (hn : b ≠ 0) : b ∈ menu M 1 y := by
  obtain ⟨l,hl,hd⟩ := hb
  cases hl with
  | step hm _ =>
    have h := hd _ (Multiset.mem_cons_self _ _)
    cases hm <;> omega
  | sep h =>
    obtain ⟨c,rfl⟩ := h
    let a (i) : M := c i
    have he (j) : shifted y a j = y j - c j := by simp [shifted,a]
    have hh := Lower.sep (M := M) (n := 1) (y := y) i a (X - C (a i))
    rw [derivative_sub,derivative_X,derivative_C,sub_zero,map_one,map_sub,aeval_X,
      aeval_C,one_div,show y i - algebraMap M K (a i) = shifted y a i from rfl,
      complement,Finset.mul_prod_erase _ (fun k => (shifted y a k)⁻¹) (Finset.mem_univ i)] at hh
    simp only [he] at hh
    exact ⟨hn,_,hh⟩

end Elementary

section Ordinary
variable [CharZero K] {x y : I → K} (hx : IsTranscendenceBasis M x)

/-- Ordinary determinant, including the last parameter coordinate. -/
def ordinary (y : I → K) := (kaehlerBasis hx).det (D M K ∘ y)

lemma basis_iff : IsTranscendenceBasis M y ↔ ordinary hx y ≠ 0 := by
  rw [tb_iff_li_span, (kaehlerBasis hx).is_basis_iff_det,isUnit_iff_ne_zero]
  rfl

lemma ordinary_update (i : I) (z : K) : ordinary hx (update x i z) = part hx i z := by
  have hd : (D M K ∘ update x i z) = update (kaehlerBasis hx) i (D M K z) := by
    funext a
    by_cases ha : a = i
    · subst a; simp
    rw [comp_apply,update_of_ne ha,update_of_ne ha,kaehlerBasis_apply]
  rw [ordinary,hd,det_replace]
  rfl

lemma compose (hy : IsTranscendenceBasis M y) (f : I → K) :
    Marked.relative hx f = ordinary hx y * Marked.relative hy f := by
  have e : (kaehlerBasis hy : I → Ω[K⁄M]) = D M K ∘ y := by
    funext i
    exact kaehlerBasis_apply _ _
  unfold Marked.relative
  rw [AlternatingMap.eq_smul_basis_det (kaehlerBasis hy) (kaehlerBasis hx).det,
    AlternatingMap.smul_apply,smul_eq_mul]
  change (kaehlerBasis hx).det (kaehlerBasis hy) * _ = _
  conv_lhs => lhs; rw [e]
  rfl

/-- A valid interpolation at the generic value of its parameter. -/
structure Valid (y : I → K) (d : K) (n : ℕ) : Prop where
  det : ordinary hx y = d
  ne : d ≠ 0
  tests : Pays M x y d (menu M n y)

variable {hx} {d : K} {n : ℕ}

theorem Valid.basis (h : Valid hx y d n) : IsTranscendenceBasis M y :=
  (basis_iff hx).mpr (h.det.trans_ne h.ne)

theorem Valid.pullback (h : Valid hx y d n) {b : K} (hb : b ∈ menu M n y) :
    ∃ f, Lower M n y f b ∧ Marked.relative h.basis f = b ∧
      Marked.relative hx f = d * b ∧ ∀ i, f i ≠ 0 := by
  obtain ⟨f,hf,he,hn⟩ := jacobians h.basis hb
  exact ⟨f,hf,he,by rw [compose hx h.basis,he,h.det],hn⟩

end Ordinary

section Finite
open Filter Topology Marked Sequences OAI.NumberTheory.Vojta.Geometry

variable [CharZero K] {x y : I → K} {hx : IsTranscendenceBasis M x}
  {d : K} {n : ℕ} [Nonempty I]

private lemma identity (hy : IsTranscendenceBasis M y) :
    Lower M n y y (relative hy y) ∧ relative hy y ≠ 0 := by
  let i : I := Classical.arbitrary I
  rw [relative_self]
  refine ⟨?_,Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hy.1.ne_zero j)⟩
  have hu : shifted y (0 : I → M) = y := funext fun j => by simp [shifted]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simpa only [hu,derivative_X,map_one,aeval_X,one_div,update_eq_self,complement]
    using Lower.sep (M := M) (n := n) (y := y) i 0 X

/-- (4.2) for a nonempty finite list of actual charts. Both the
list and the exceptional coefficients are fixed before realization. -/
theorem Valid.bonus (h : Valid hx y d n) :
    ∃ (S : Finset M) (R : Finset (I → K)), R.Nonempty ∧
      (∀ f ∈ R, Lower M n y f (relative h.basis f) ∧
        relative hx f = d * relative h.basis f ∧ relative hx f ≠ 0) ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (φ : K →+* Q u)
        (hh : Tendsto H u atTop), (∀ c, φ (algebraMap M K c) ∈ k hh) →
        ∀ {X Y : I → ι → ℚ} {D : ι → ℚ},
        (∀ i, Ultrafield.mk (X i) = φ (x i)) → (∀ i, Ultrafield.mk (Y i) = φ (y i)) →
        Ultrafield.mk D = φ d → ∃ B : ι → Finset Nat.Primes,
        Tendsto (fun r => CRT.width (B r) / H r) u (𝓝 0) ∧
        (∀ r p, p ∉ B r ↔ ∀ c ∈ S, vp p ((φ (algebraMap M K c)).rep r) ≤ 1) ∧
        ∀ᶠ r in u, ∀ p, p ∉ B r →
          New (vp p) (fun i => X i r) (fun i => Y i r) (D r) →
          ∃ f ∈ R, (p.val : ℝ) ≤ vp p (D r * (φ (relative h.basis f)).rep r) := by
  classical
  obtain ⟨S,R,hs⟩ := h.tests.cover
  choose f hf hj hk _ using fun b : menu M n y => h.pullback b.property
  refine ⟨S,insert y (R.image f),Finset.insert_nonempty ..,?_,?_⟩
  · intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · obtain ⟨hf',hne⟩ := identity (n := n) h.basis
      rw [compose hx h.basis,h.det]
      exact ⟨hf',rfl,mul_ne_zero h.ne hne⟩
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hF
    rw [hj,hk]
    exact ⟨hf b,rfl,mul_ne_zero h.ne b.property.1⟩
  intro ι u H φ hh hm X Y D hX hY hD
  obtain ⟨B,hB,hc,he⟩ := finite_bonus φ hX hY hD hh hm hs
  refine ⟨B,hB,hc,?_⟩
  filter_upwards [he] with r hr p hp hn
  obtain ⟨b,hb,hg⟩ := hr p hp hn
  exact ⟨f b, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb),by rwa [hj]⟩

end Finite

end VojtaGVF.Bonus
