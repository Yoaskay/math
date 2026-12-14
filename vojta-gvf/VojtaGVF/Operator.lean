module
public import VojtaGVF.Plucker
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Module Function CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.LogFibre

variable {K F I J D : Type} [Field F] [NumberField F] [Fintype I] [Fintype J] [Fintype D]
  {X : Scheme.{0}} {P : X.Line} {M : ModSh.{0,0,0} X.𝒪} {z : X}
  {s : D → M.Raw} {a : J → X.Raw} {t : I → M.Hom P.toMod}
  {n l : ℕ}

/-- A dual generating family has a right inverse on the stalk. -/
private lemma right_inverse {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis (Fin n) R V) (f : I → Dual R V)
    (hf : Submodule.span R (Set.range f) = ⊤) (a : R) :
    ∃ v : I → V, ∀ u, a • u = ∑ i, f i u • v i := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R (v := f)
    (x := a • b.coord j)).mp (by rw [hf]; exact Submodule.mem_top)
  refine ⟨fun i => ∑ j, c j i • b j,fun u => ?_⟩
  conv_lhs => rw [← b.sum_repr u]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j => f i u • c j i • b j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := DFunLike.congr_fun (hc j) u
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at he
  change a • b.coord j u • b j = _
  simp_rw [← mul_smul, mul_comm (f _ u)]
  rw [← Finset.sum_smul,he]

private lemma split_near (h : M.VBOfRank n) {r : X.Raw} (hr : P.RegAt z r)
    (ht : Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) :
    ∃ v : I → M.Raw, (∀ i, M.TwRegAt P z (v i)) ∧
      ∀ᶠ y in 𝓝 z, ∀ u : M y, (r y)^2 • u = ∑ i, forms t y i u • v i y := by
  obtain ⟨s,hs,hb⟩ := ModSh.freeAt_iff_basis.mp (h z)
  obtain ⟨b,he⟩ := hb.self_of_nhds
  obtain ⟨w,hw⟩ := right_inverse b _ ht (r z ^ 2)
  have hw' (i) : ∃ v : M.Raw, M.TwRegAt P z v ∧ v z = w i :=
    (M.twist P).exists_regAt (x := z) (w i)
  choose v hv he' using hw'
  refine ⟨v,hv,?_⟩
  have eq (j) : ∀ᶠ y in 𝓝 z, (r y)^2 • s j y = ∑ i, forms t y i (s j y) • v i y := by
    have hl : M.TwRegAt (P * P) z ((r * r) • s j) := (hr.mul hr).smul_twist (hs j)
    let g (i) : X.Raw := (t i).rawMap (s j)
    have hv' (i) : M.TwRegAt P z (v i) := hv i
    have hu : M.TwRegAt (P * P) z (∑ i, g i • v i) :=
      (M.twist _).regAt_sum fun i _ => (hv' i).smul (L := P) ((t i).regAt (hs j))
    have e : ((r * r) • s j) z = (∑ i, g i • v i) z := by
      rw [Finset.sum_apply]
      change (r z * r z) • s j z = ∑ i, forms t z i (s j z) • v i z
      simp_rw [he',← pow_two]
      exact hw _
    filter_upwards [Sheets.RegAt.eventuallyEq hl hu e] with y hy
    rw [Finset.sum_apply] at hy
    rw [pow_two]
    exact hy
  filter_upwards [hb,eventually_all.mpr eq] with y ⟨c,hc⟩ he
  have e : (r y)^2 • LinearMap.id (R := X.Os y) (M := M y) =
      ∑ i, (forms t y i).smulRight (v i y) := by
    refine c.ext fun j => ?_
    rw [hc,LinearMap.sum_apply]
    exact he j
  intro u
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.smulRight_apply]
    using DFunLike.congr_fun e u

private lemma norm_nn (x : X.pt F) (w : Place F) (v : DualFibre M x) :
    0 ≤ norm a s x w v := div_nonneg (peak_nonneg ..) (peak_nonneg ..)

private lemma express {x : X.pt F} {w : Place F} {v : I → M.Raw} {j : J}
    (he : ∀ u : M x.support,
      (a j x.support)^2 • u = ∑ i, forms t x.support i u • v i x.support)
    (hj : w.abv (x.eval (a j)) = peak w (x.eval ∘ a)) (hp : 0 < peak w (x.eval ∘ a))
    (l : DualFibre M x) {C : ℝ} (hc : size v x w l ≤ Real.exp C * size s x w l) :
    ∃ c : I → F, l = ∑ i, c i • formAt t x i ∧
      ∀ i, w.abv (c i) * peak w (x.eval ∘ a) ≤ Real.exp C * norm a s x w l := by
  have hn := w.abv.pos_iff.mp (hj.symm ▸ hp : 0 < w.abv (x.eval (a j)))
  refine ⟨fun i => l (v i x.support) / x.eval (a j) ^ 2,?_,fun i => ?_⟩
  · apply LinearMap.ext
    intro u
    have h := congrArg l (he u)
    rw [LinearMap.map_smulₛₗ,map_pow,smul_eq_mul,map_sum] at h
    rw [LinearMap.sum_apply,← mul_right_inj' (pow_ne_zero 2 hn),Finset.mul_sum]
    change x.eval (a j) ^ 2 * l u = _ at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smulₛₗ,smul_eq_mul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hn),mul_comm]
    rfl
  · rw [map_div₀,map_pow,hj,norm,← mul_div_assoc,pow_two]
    field_simp
    exact (le_peak w (fun i => l (v i x.support)) i).trans hc

variable [Field K] [NumberField K] (π : X ⟶ Sp K) [IsProper π]

/-- Costs of expressing a tangent vector in terms of the twisted
tangent generators, in the norm of the cotangent generators. -/
def Controlled (a : J → X.Raw) (s : D → M.Raw) (t : I → M.Hom P.toMod)
    (x : X.pt F) (w : Place F) (C : ℝ) : Prop :=
  ∀ v : DualFibre M x, ∃ c : I → F, v = ∑ i, c i • formAt t x i ∧
    ∀ i, w.abv (c i) * peak w (x.eval ∘ a) ≤ Real.exp C * norm a s x w v

include π in
theorem controlled (h : M.VBOfRank n) (ha : P.Generates a) (hs : System M P s)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F),
      Controlled a s t x w (C w.base) := by
  apply heightSpec.uniform π (fun x w => Controlled a s t x w)
  · intro F _ _ x w A B hl h v
    obtain ⟨c,hc,he⟩ := h v
    exact ⟨c,hc,fun i => (he i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) (norm_nn x w v))⟩
  intro ι u E _ _ x w z hc
  choose v hv he using fun j => split_near h (ha.reg j z) (ht z)
  choose C hC using fun j => near_size hc (fun i => hs.reg i z) (hv j) (hs.generate z)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,?_⟩
  filter_upwards [hc.support.eventually (eventually_all.mpr he),eventually_all.mpr hC]
    with i hi h' l
  have hp := peak_pos ha (x i) (w i)
  obtain ⟨j,hj⟩ := largest_eq (fun j : Option J =>
    j.elim 0 (fun k => (w i).abv ((x i).eval (a k))))
  change peak (w i) ((x i).eval ∘ a) = _ at hj
  rcases j with _|j
  · exact (hp.ne' hj).elim
  refine express (v := v j) (j := j) (hi j) hj.symm hp l
    ((h' j l).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hB (Set.mem_range_self j) _)) (peak_nonneg ..)))

def exteriorNorm (a : J → X.Raw) (t : I → M.Hom P.toMod)
    (x : X.pt F) (w : Place F) (q : DualFibre M x [⋀^Fin l]→ₗ[F] F) :=
  wedgeNorm l (x.eval ∘ a) (fun f => q (formAt t x ∘ f)) w

private lemma control_value (ha : P.Generates a) {x : X.pt F} {w : Place F} {C : ℝ}
    (hc : Controlled a s t x w C)
    (q : DualFibre M x [⋀^Fin l]→ₗ[F] F) (v : Fin l → DualFibre M x) :
    w.abv (q v) ≤ Real.exp (triangle (Fintype.card (Fin l → I)) w.base + l*C) *
      exteriorNorm a t x w q * ∏ j, norm a s x w (v j) := by
  classical
  choose c he hb using fun j => hc (v j)
  have H : q v = ∑ f : Fin l → I, (∏ j, c j (f j)) * q (formAt t x ∘ f) := by
    conv_lhs => rw [funext he]
    refine (q.toMultilinearMap.map_sum (fun j i => c j i • formAt t x i)).trans ?_
    exact Finset.sum_congr rfl fun f _ => q.map_smul_univ (fun j => c j (f j)) (formAt t x ∘ f)
  have hp := peak_pos ha x w
  have hq : 0 ≤ exteriorNorm a t x w q :=
    div_nonneg (peak_nonneg ..) (pow_nonneg hp.le _)
  have hv := Finset.prod_nonneg (s := Finset.univ) (fun j _ => norm_nn (a := a) (s := s) x w (v j))
  rw [H,Real.exp_add,mul_assoc,mul_assoc,← mul_assoc (Real.exp ((l : ℝ) * C))]
  refine sum_est w _ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hq) hv) fun f => ?_
  have hb' := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => mul_nonneg (w.abv.nonneg (c j (f j))) hp.le) (fun j _ => hb j (f j))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul] at hb'
  have H' := mul_le_mul hb' (le_peak w (fun g => q (formAt t x ∘ g)) f)
    (w.abv.nonneg _) (mul_nonneg (Real.exp_pos _).le hv)
  rw [map_mul,map_prod,exteriorNorm,wedgeNorm,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hp l)]
  convert H' using 1 <;> ring

include π in
/-- Uniform operator inequality, also for varying fields of evaluation.
The factor is one off a fixed finite set of rational places. -/
theorem operator_bound (l : ℕ) (h : M.VBOfRank n) (ha : P.Generates a) (hs : System M P s)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F)
      (q : DualFibre M x [⋀^Fin l]→ₗ[F] F) (v : Fin l → DualFibre M x),
        w.abv (q v) ≤ Real.exp (C w.base) * exteriorNorm a t x w q *
          ∏ j, norm a s x w (v j) := by
  obtain ⟨C,hC⟩ := controlled π h ha hs ht
  refine ⟨triangle (Fintype.card (Fin l → I)) + l • C,?_⟩
  intro F _ _ x w q v
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
  exact control_value ha (hC x w) q v

omit [Fintype I] [Fintype D] in
private lemma near_pair {ι : Type} {u : Ultrafilter ι} {E : ι → Type}
    [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    {x : ∀ i, X.pt (E i)} {w : ∀ i, Place (E i)}
    (hc : IsCenter u x w z) (ha : P.Generates a) (hs : System M P s) (i : I) (d : D) :
    ∃ C : PlaceBound, ∀ᶠ m in u,
      (w m).abv (formAt t (x m) i (s d (x m).support)) ≤
        Real.exp (C (w m).base) * (peak (w m) ((x m).eval ∘ a))^2 := by
  obtain ⟨j,hj⟩ := ha.exists_isUnit z
  let r : X.Raw := (t i).rawMap (s d)
  have hr : (P*P).RegAt z r := ((t i).twist P).regAt (hs.reg d z)
  have hg := (ha.reg j z).mul (ha.reg j z)
  obtain ⟨b,hb,he⟩ := hg.exists_inv (hj.mul hj)
  change X.Raw at b
  have hh : (1 : X.Line).RegAt z (r * b) := by simpa only [mul_inv_cancel] using hr.mul hb
  obtain ⟨C,hC⟩ := hc.upper hh.scheme
  refine ⟨C,?_⟩
  filter_upwards [hC,hc.support.eventually he] with m hm hm'
  have h1 : (x m).eval (a j * a j) * (x m).eval b = 1 := by
    rw [← map_mul,← map_one (x m).eval]
    exact (x m).eval_congr hm'
  have h2 : (x m).eval r = (x m).eval (r*b) * (x m).eval (a j * a j) := by
    rw [map_mul,mul_assoc,mul_comm ((x m).eval b),h1,mul_one]
  change (w m).abv ((x m).eval r) ≤ _
  rw [h2,map_mul,map_mul (x m).eval (a j),map_mul (w m).abv,pow_two]
  have hj' := le_peak (w m) ((x m).eval ∘ a) j
  exact mul_le_mul hm (mul_le_mul hj' hj' ((w m).abv.nonneg _) (peak_nonneg ..))
    (mul_nonneg ((w m).abv.nonneg _) ((w m).abv.nonneg _)) (Real.exp_pos _).le

include π in
theorem forms_bound (ha : P.Generates a) (hs : System M P s) (t : I → M.Hom P.toMod) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F)
      (i : I), norm a s x w (formAt t x i) ≤ Real.exp (C w.base) * peak w (x.eval ∘ a) := by
  apply heightSpec.uniform π (fun x w c => ∀ i, norm a s x w (formAt t x i) ≤
    Real.exp c * peak w (x.eval ∘ a))
  · intro F _ _ x w A B h k i
    exact (k i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (peak_nonneg ..))
  intro ι u E _ _ x w z hc
  choose C hC using fun j : I × D => near_pair (t := t) hc ha hs j.1 j.2
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,?_⟩
  filter_upwards [eventually_all.mpr hC] with m hm i
  rw [norm,div_le_iff₀ (peak_pos ha _ _),mul_assoc,← pow_two]
  refine peak_le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) fun j =>
    (hm (i,j)).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hB (Set.mem_range_self (i,j)) _)) (sq_nonneg _))

include π in
/-- Dual norm comparison in degree one. We express the operator norm
by its upper bounds b, so no choice of a supremum is required. -/
theorem dual_bound (ha : P.Generates a) (hs : System M P s) (t : I → M.Hom P.toMod) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F)
      (q : DualFibre M x [⋀^Fin 1]→ₗ[F] F) {b : ℝ}, 0 ≤ b →
      (∀ v, w.abv (q v) ≤ b * ∏ j, norm a s x w (v j)) →
        exteriorNorm a t x w q ≤ Real.exp (C w.base) * b := by
  obtain ⟨C,hC⟩ := forms_bound π ha hs t
  refine ⟨C,?_⟩
  intro F _ _ x w q b hb hq
  rw [exteriorNorm,wedgeNorm,pow_one,div_le_iff₀ (peak_pos ha _ _)]
  refine peak_le (mul_nonneg (mul_nonneg (Real.exp_pos _).le hb) (peak_nonneg ..)) fun f => ?_
  refine (hq _).trans ?_
  rw [Fin.prod_univ_one,mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ _ (f 0)) hb

include π in
/-- Off a fixed finite exceptional set the degree-one norm equals
the dual norm exactly. This includes all places of all finite extensions
lying above any good prime. -/
theorem good_dual (h : M.VBOfRank n) (ha : P.Generates a) (hs : System M P s)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) :
    ∃ S : Finset (Option Nat.Primes), ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) (w : Place F), w.base ∉ S →
      ∀ (q : DualFibre M x [⋀^Fin 1]→ₗ[F] F) {b : ℝ}, 0 ≤ b →
        (exteriorNorm a t x w q ≤ b ↔
          ∀ v, w.abv (q v) ≤ b * ∏ j, norm a s x w (v j)) := by
  obtain ⟨A,hA⟩ := operator_bound π 1 h ha hs ht
  obtain ⟨B,hB⟩ := dual_bound π ha hs t
  refine ⟨A.support ∪ B.support,?_⟩
  intro F _ _ x w hw q b hb
  simp only [Finset.mem_union,Finsupp.mem_support_iff,not_or,not_not] at hw
  constructor
  · intro hq v
    have e := hA x w q v
    rw [hw.1,Real.exp_zero,one_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right hq (Finset.prod_nonneg fun _ _ => norm_nn ..))
  · intro hv
    simpa only [hw.2,Real.exp_zero,one_mul] using hB x w q hb hv

end VojtaGVF.LogFibre
