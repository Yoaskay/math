module
public import VojtaGVF.Operator
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom
public import OAI.NumberTheory.Vojta.Geometry.Height.Center
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter Topology Module Function CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.LogFibre

variable {K I : Type} [Field K] [NumberField K] {X U Y : Scheme.{0}}
  {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} {w : ∀ i, Place (F i)} {c : X}

/-- The valuative criterion lifts a centre through a proper chart,
as soon as its projection belongs to the chosen open. -/
theorem lift_center [QuasiSeparatedSpace X] [IsAffine U]
    (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ U) [IsProper p]
    {y : ∀ i, Y.pt (F i)} (h : IsCenter u (fun i => (p ≫ j).pt (y i)) w c)
    (hc : c ∈ Set.range j) :
    ∃ b : Y, IsCenter u y w b ∧ j (p b) = c := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := quasiSeparatedSpace_of_quasiSeparated p
  have := quasiCompact_of_compactSpace (p ≫ j)
  obtain ⟨a,ha⟩ := exists_ultrapoint u y
  obtain ⟨t,ht,rfl⟩ := ((ha.map (p ≫ j)).isCenter_iff _).mp h
  let R := centerRing u w
  have he : p.pt a = (t.lift j hc).map (algebraMap R (Ultrafield u F)) := by
    apply j.pt_injective
    rw [Scheme.pt.pt_map,Scheme.pt.pt_lift,← Scheme.pt.pt_comp]
    exact ht.symm
  obtain ⟨b,hb,hb'⟩ := (p.existsUnique_val _ a he).exists
  refine ⟨b.support,ha.isCenter_of_extension hb',?_⟩
  rw [← Scheme.pt.support_pt,← Scheme.pt.support_pt,hb,Scheme.pt.pt_lift]

private lemma reindex (h : IsCenter u x w c) (d : ι → ι) (hd : ∀ᶠ i in u, d i = i)
    {E : ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    (e : ∀ i, F (d i) →+* E i) (v : ∀ i, Place (E i))
    (hv : ∀ i, (v i).comap (e i) = w (d i)) :
    IsCenter u (fun i => (x (d i)).map (e i)) v c := by
  have H : Tendsto d u u := tendsto_id.congr' (hd.mono fun _ ht => ht.symm)
  have hw (i) := ((v i).base_comap (e i)).symm.trans (congrArg Place.base (hv i))
  have ha (i) (s : X.Raw) : (v i).abv (((x (d i)).map (e i)).eval s) =
      (w (d i)).abv ((x (d i)).eval s) := by
    rw [Scheme.pt.eval_map,← Place.abv_comap,hv]
  constructor
  · simp only [Scheme.pt.support_map]
    exact h.support.comp H
  · intro s hs
    obtain ⟨C,hC⟩ := h.upper hs
    refine ⟨C,?_⟩
    filter_upwards [H.eventually hC] with i hi
    rwa [ha,hw]
  · intro s hs
    rw [h.unit_iff hs]
    simp only [ha,hw]
    exact exists_congr fun C => eventually_congr
      (hd.mono fun i hi => by rw [hi])

variable (π : X ⟶ Sp K) [IsProper π] {A T : I → Scheme.{0}}
  [∀ i, IsAffine (A i)] (j : ∀ i, A i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (p : ∀ i, T i ⟶ A i) [∀ i, IsProper (p i)]

include π in
/-- Choose an affine open *before* the extension of fields, places and
the lift to the proper chart. In particular this works for finite charts.
Any monotone estimate testable along centres admits this uniform version. -/
theorem chart_uniform (cover : ∀ z : X, ∃ i, z ∈ Set.range (j i))
    (P : ∀ i, ∀ {F : Type} [Field F] [NumberField F], (T i).pt F → Place F → ℝ → Prop)
    (mono : ∀ i, ∀ {F : Type} [Field F] [NumberField F] (x : (T i).pt F) (w : Place F),
      Monotone (P i x w))
    (test : ∀ i, ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
      [∀ d, Field (F d)] [∀ d, NumberField (F d)]
      {x : ∀ d, (T i).pt (F d)} {w : ∀ d, Place (F d)} {z : T i},
      IsCenter u x w z → ∃ C : PlaceBound, ∀ᶠ d in u, P i (x d) (w d) (C (w d).base)) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F),
      ∃ i, x.support ∈ Set.range (j i) ∧
        ∀ {E : Type} [Field E] [NumberField E] (e : F →+* E) (v : Place E),
          v.comap e = w → ∀ y : (T i).pt E, (p i ≫ j i).pt y = x.map e →
            P i y v (C w.base) := by
  classical
  have := quasiSeparatedSpace_of_quasiSeparated π
  by_contra! bad
  choose F fld nf x w bad using bad
  let u := Ultrafilter.of (atTop (α := PlaceBound))
  obtain ⟨c,hc⟩ := centerSpec.exists_center π u x w
  obtain ⟨i,hi⟩ := cover c
  have ho : ∀ᶠ d in u, (x d).support ∈ Set.range (j i) :=
    hc.support.eventually ((j i).isOpenEmbedding.isOpen_range.eventually_mem hi)
  obtain ⟨d₀,h₀⟩ := ho.exists
  let g (d) := if (x d).support ∈ Set.range (j i) then d else d₀
  have hg : ∀ᶠ d in u, g d = d := ho.mono fun _ h => ite_eq_left h
  have hv (d) : (x (g d)).support ∈ Set.range (j i) := by
    by_cases h : (x d).support ∈ Set.range (j i)
    · exact (show g d = d from ite_eq_left h).symm ▸ h
    · rw [show g d = d₀ from ite_eq_right h]
      exact h₀
  choose E fe ne e v h₁ y h₂ hn using fun d => bad (g d) i (hv d)
  have hc' := reindex hc g hg e v h₁
  rw [← funext h₂] at hc'
  obtain ⟨z,hz,_⟩ := lift_center (j i) (p i) hc' hi
  obtain ⟨C,hC⟩ := test i hz
  have hle : ∀ᶠ d in u, C ≤ g d := by
    filter_upwards [hg,show ∀ᶠ d in u, C ≤ d from
      Ultrafilter.of_le _ (eventually_ge_atTop C)] with d hd h
    rwa [hd]
  obtain ⟨d,hP,h⟩ := (hC.and hle).exists
  have he := ((v d).base_comap (e d)).symm.trans (congrArg Place.base (h₁ d))
  rw [he] at hP
  exact hn d (mono i _ _ (h _) hP)

/-- A norm of the first kind in (7.3) on the dual of a fibre.
The auxiliary line and both systems can vary with the chart. -/
structure Presentation (M : ModSh.{0,0,0} X.𝒪) where
  P : X.Line
  J : Type
  D : Type
  fj : Fintype J
  fd : Fintype D
  a : J → X.Raw
  s : D → M.Raw
  ha : P.Generates a
  hs : System M P s

attribute [instance] Presentation.fj Presentation.fd
namespace Presentation
variable {M N : ModSh.{0,0,0} X.𝒪} (A : Presentation M) (B : Presentation N)
  (φ : N.Hom M)

def value {E : Type} [Field E] [NumberField E] (y : X.pt E) (v : Place E) (u : DualFibre M y) :=
  norm A.a A.s y v u

def act {E : Type} [Field E] (y : X.pt E) (u : DualFibre M y) : DualFibre N y where
  toFun v := u (φ y.support v)
  map_add' v w := by rw [map_add,map_add]
  map_smul' r v := by
    let f : N y.support →ₗ[X.Os y.support] M y.support := φ y.support
    exact (congrArg u (map_smul f r v)).trans (u.map_smulₛₗ r _)

def Bound {E : Type} [Field E] [NumberField E] (y : X.pt E) (v : Place E) (C : ℝ) :=
  ∀ u, B.value y v (act φ y u) ≤ Real.exp C * A.value y v u

theorem mono {E : Type} [Field E] [NumberField E] (y : X.pt E) (v : Place E) :
    Monotone (A.Bound B φ y v) :=
  fun _ _ h hB u => (hB u).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (div_nonneg (peak_nonneg ..) (peak_nonneg ..)))

lemma span (x : X) :
    Submodule.span (X.Os x) (Set.range fun i => twisted B.a A.s i x) = ⊤ := by
  obtain ⟨j,hj⟩ := B.ha.exists_isUnit x
  obtain ⟨r,hr⟩ := hj.exists_left_inv
  apply top_unique
  rw [← A.hs.generate x]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e := congrArg (· • A.s i x) hr
  rw [mul_smul,one_smul] at e
  change A.s i x ∈ _
  rw [← e]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(j,i),rfl⟩)

lemma near (hc : IsCenter u x w c) :
    ∃ C : PlaceBound, ∀ᶠ i in u, A.Bound B φ (x i) (w i) (C (w i).base) := by
  let t : B.D → M.Raw := fun j => φ.rawMap (B.s j)
  have hs (p) : M.TwRegAt (B.P * A.P) c (twisted B.a A.s p) :=
    (A.hs.reg p.2 c).smul (B.ha.reg p.1 c)
  have ht (p) : M.TwRegAt (B.P * A.P) c (twisted A.a t p) := by
    rw [mul_comm]
    have h : M.TwRegAt B.P c (t p.2) := (φ.twist B.P).regAt (B.hs.reg p.2 c)
    exact h.smul (A.ha.reg p.1 c)
  obtain ⟨C,hC⟩ := near_size hc hs ht (A.span B c)
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi l
  have e := hi l
  rw [size_twisted,size_twisted] at e
  change size t (x i) (w i) l / peak (w i) ((x i).eval ∘ B.a) ≤
    _ * (size A.s (x i) (w i) l / peak (w i) ((x i).eval ∘ A.a))
  rw [← mul_div_assoc,div_le_div_iff₀ (peak_pos B.ha _ _) (peak_pos A.ha _ _)]
  rw [mul_comm (size ..),mul_assoc, mul_comm (size ..)]
  exact e

end Presentation

namespace Presentation
variable {M : ModSh.{0,0,0} X.𝒪} (R : Presentation M) (l : ℕ)

def products (j : Fin l → R.J) : X.Raw := ∏ i, R.a (j i)
def wedges (d : Fin l → R.D) : (M.exterior l).Raw := fun z =>
  Wedge.wedge (X.Os z) l (fun i => R.s (d i) z)

lemma products_gen : (R.P^l).Generates (R.products l) := by
  constructor
  · intro j
    simpa only [products,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      LineBundle.reg_prod (N := fun _ => R.P) (I := Finset.univ)
        (f := fun i => R.a (j i)) (fun i _ => R.ha.reg _)
  intro z
  obtain ⟨j,hj⟩ := R.ha.exists_isUnit z
  exact ⟨fun _ => j,by simpa [products,Finset.prod_apply] using hj.pow l⟩

lemma wedges_gen : System (M.exterior l) (R.P^l) (R.wedges l) := by
  constructor
  · intro d z
    obtain ⟨u,hu⟩ := R.P.exists_frame z
    have h : (R.P^l).RegAt z (↑(u^l)) := hu.pow l
    apply h.tw_iff.mpr
    have ht (i : Fin l) := hu.tw_iff.mp (R.hs.reg (d i) z)
    refine Sheets.RegAt.congr (M.regAt_wedge ht) ?_
    filter_upwards with y
    change Wedge.wedge (X.𝒪.stalk y) l (fun i => ((u⁻¹).val y : X.𝒪.stalk y) • R.s (d i) y) =
      (((u ^ l)⁻¹).val y : X.𝒪.stalk y) • Wedge.wedge (X.𝒪.stalk y) l (fun i => R.s (d i) y)
    rw [AlternatingMap.map_smul_univ _ (fun _ => ((u⁻¹).val y : X.𝒪.stalk y)) (fun i => R.s (d i) y)]
    simp [← inv_pow]
  intro z
  refine top_unique ?_
  rw [← Wedge.wedge_span_of_span (R.hs.generate z) l]
  apply Submodule.span_mono
  rintro _ ⟨v,hv,rfl⟩
  choose f hf using fun i => hv (Set.mem_range_self i)
  exact ⟨f,congrArg (Wedge.wedge (X.Os z) l) (funext hf)⟩

/-- A presentation for all exterior minors. -/
def exterior : Presentation (M.exterior l) where
  P := R.P^l
  J := Fin l → R.J
  D := Fin l → R.D
  fj := inferInstance
  fd := inferInstance
  a := R.products l
  s := R.wedges l
  ha := R.products_gen l
  hs := R.wedges_gen l

variable {E : Type} [Field E] [NumberField E]

lemma products_peak (x : X.pt E) (w : Place E) :
    peak w (x.eval ∘ R.products l) = peak w (x.eval ∘ R.a) ^ l := by
  have hp := peak_pos R.ha x w
  apply le_antisymm
  · apply peak_le (pow_nonneg hp.le _)
    intro j
    rw [comp_apply,products,map_prod,map_prod]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => w.abv.nonneg (x.eval (R.a (j i))))
        (fun i _ => le_peak w (x.eval ∘ R.a) (j i))
  obtain ⟨i,h⟩ := largest_eq (fun i : Option R.J => i.elim 0 (fun j => w.abv (x.eval (R.a j))))
  change peak w (x.eval ∘ R.a) = _ at h
  rcases i with _|i
  · exact (hp.ne' h).elim
  refine le_trans ?_ (le_peak w (x.eval ∘ R.products l) (fun _ => i))
  simp [h, products, map_pow]

abbrev dualSheaf (h : M.FP) := h.ihom X.𝒪.self

variable {P : X.Line} {J D : Type} [Fintype J] [Fintype D]
  {a : J → X.Raw} {t : D → M.Hom P.toMod} (h : M.FP)
  (ha : P.Generates a) (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤)

def ofForms (ha : P.Generates a)
    (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤) :
    Presentation (dualSheaf h) where
  P := P
  J := J
  D := D
  fj := inferInstance
  fd := inferInstance
  a := a
  s i z := forms t z i
  ha := ha
  hs := by
    refine ⟨fun i z => ?_,ht⟩
    obtain ⟨u,hu⟩ := P.exists_frame z
    rw [hu.tw_iff]
    apply h.regAt_ihom_iff.mpr
    intro r hr
    exact hu.frame_iff.mp ((t i).regAt hr)

/-- Specialize a covector and then pair it with the fibre. -/
def specializeDual (x : X.pt E) : Dual (X.Os x.support) (M x.support) →ₛₗ[x.evalOs] DualFibre M x where
  toFun f :=
    { toFun := fun v => x.evalOs (f v)
      map_add' := by intros; rw [map_add,map_add]
      map_smul' := by intros; rw [map_smul,smul_eq_mul,map_mul]; rfl }
  map_add' f g := LinearMap.ext fun v => map_add x.evalOs (f v) (g v)
  map_smul' a f := LinearMap.ext fun v => map_mul x.evalOs a (f v)

def wedgeValue (x : X.pt E) (q : DualFibre M x [⋀^Fin l]→ₗ[E] E) :
    DualFibre ((dualSheaf h).exterior l) x :=
  Wedge.liftComp (M := Dual (X.Os x.support) (M x.support)) (specializeDual (M := M) x) q

/-- The second norm in (7.3) is an instance of the same metric on a
dual fibre. Thus the chart operator estimates apply to it as well. -/
theorem exterior_eq (x : X.pt E) (w : Place E) (q : DualFibre M x [⋀^Fin l]→ₗ[E] E) :
    ((ofForms h ha ht).exterior l).value x w (wedgeValue l h x q) = exteriorNorm a t x w q := by
  let A := ofForms h ha ht
  change size (A.wedges l) x w _ / peak w (x.eval ∘ A.products l) = _
  rw [products_peak,exteriorNorm,wedgeNorm,size]
  have he (d : Fin l → D) :
      wedgeValue l h x q (A.wedges l d x.support) = q (formAt t x ∘ d) := by
    exact (Wedge.liftComp_wedge (specializeDual (M := M) x) q
      (fun i => forms t x.support (d i)))
  exact congrArg (fun r : (Fin l → D) → E => peak w r / peak w (x.eval ∘ a) ^ l) (funext he)

section Pull

variable {M : ModSh.{0,0,0} X.𝒪} (R : Presentation M) (f : Y ⟶ X)

private lemma pull_span {D L B C : Type} [Fintype D] [CommRing B] [CommRing C] {U : Type}
    [AddCommGroup L] [Module B L] [AddCommGroup U] [Module C U]
    {σ : B →+* C} (g : L →ₛₗ[σ] U) (hg : IsBC σ g) (s : D → L)
    (hs : Submodule.span B (Set.range s) = ⊤) :
    Submodule.span C (Set.range (g ∘ s)) = ⊤ := by
  apply top_unique
  rw [← hg.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun B (v := s) (x := b)).mp
    (by rw [hs]; exact Submodule.mem_top)
  rw [← ha,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- A pullback metric uses the same lists of generators. -/
def pull : Presentation (f.map𝒪.pullMod M) where
  J := R.J
  D := R.D
  fj := R.fj
  fd := R.fd
  P := f.lineMap R.P
  a j := f.rawMap (R.a j)
  s i := (f.map𝒪.unitMod M).rawMap (R.s i)
  ha := R.ha.pull f
  hs := by
    refine ⟨fun i z => ?_,fun z => ?_⟩
    · obtain ⟨u,hu⟩ := R.P.exists_frame (f z)
      have hv : (f.lineMap R.P).RegAt z (Units.map f.rawMap.toMonoidHom u).val :=
        hu.pull f z
      apply hv.tw_iff.mpr
      have h := (f.map𝒪.unitMod M).regAt (x := z) (hu.tw_iff.mp (R.hs.reg i (f z)))
      rw [LinearMap.map_smulₛₗ] at h
      rw [← map_inv]
      exact h
    exact pull_span ((f.map𝒪.unitMod M).stalkOs z) (f.map𝒪.isBC_unitMod M z)
      (fun i => R.s i (f z)) (R.hs.generate (f z))

variable {E : Type} [Field E] [NumberField E] (y : Y.pt E)

def restrictDual (v : DualFibre (f.map𝒪.pullMod M) y) : DualFibre M (f.pt y) where
  toFun b := v ((f.map𝒪.unitMod M).stalkOs y.support b)
  map_add' b c := (congrArg v (map_add ((f.map𝒪.unitMod M).stalkOs y.support) b c)).trans
    (map_add v _ _)
  map_smul' a b := by
    rw [Scheme.pt.evalOs_pt]
    exact (congrArg v (((f.map𝒪.unitMod M).stalkOs y.support).map_smulₛₗ a b)).trans
      (v.map_smulₛₗ _ _)

theorem pull_eq (w : Place E) (v : DualFibre (f.map𝒪.pullMod M) y) :
    (R.pull f).value y w v = R.value (f.pt y) w (restrictDual f y v) := by
  have eq : (f.pt y).eval ∘ R.a = y.eval ∘ ((R.pull f).a) :=
    funext fun j => Scheme.pt.eval_pt f y _
  rw [value,value,norm,norm,eq]
  rfl

end Pull
end Presentation

include π in
/-- Uniform bounds for finitely many regular bundle maps per chart.
The charts may be any proper maps over the affine opens. The same
chart works for every lift over an arbitrary extension and every map. -/
theorem chart_operator (cover : ∀ z : X, ∃ i, z ∈ Set.range (j i))
    {D : I → Type} [∀ i, Finite (D i)] {M N : ∀ i, D i → ModSh.{0,0,0} (T i).𝒪}
    (R : ∀ i d, Presentation (M i d)) (S : ∀ i d, Presentation (N i d))
    (φ : ∀ i d, (N i d).Hom (M i d)) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : Place F),
      ∃ i, x.support ∈ Set.range (j i) ∧
        ∀ {E : Type} [Field E] [NumberField E] (e : F →+* E) (v : Place E),
          v.comap e = w → ∀ y : (T i).pt E, (p i ≫ j i).pt y = x.map e →
            ∀ d, (R i d).Bound (S i d) (φ i d) y v (C w.base) := by
  apply chart_uniform π j p cover (fun i {_} [_] [_] y v b => ∀ d, (R i d).Bound (S i d) (φ i d) y v b)
  · intro i F _ _ y v A B hab h d
    exact (R i d).mono _ _ y v hab (h d)
  intro i ι u E _ _ x w z h
  choose C hC using fun d => (R i d).near (S i d) (φ i d) h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,?_⟩
  filter_upwards [eventually_all.mpr hC] with k hk d
  exact (R i d).mono _ _ _ _ (hB (Set.mem_range_self d) _) (hk d)

end VojtaGVF.LogFibre
