module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.NSMemOneIff
open LatticeSystem
universe u
variable {R : Type} [CommRing R] {M N : LatticeSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def MemOneIff (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem MemOneIff.eq216 {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) (h' : MemOneIff Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem MemOneIff.eq215 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : MemOneIff Γ f) (h' : MemOneIff Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem MemOneIff.fn20 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) : Γ.map (selMat R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.mem_map_selMat_one.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem MemOneIff.eq17 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) :
    Γ ⊓ Sub.pullback (selMat R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.mem_pullback_selMat_one.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem memOne {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selMat R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.pullback (selMat R Sum.inl) ⊥ = ⊥) : ∃ f, MemOneIff Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.mem_pullback_selMat_one.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (selMat R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.mem_map_selMat_one.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem MemOneIff.fn277 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) (φ : M.Hom N) : ∃ g, MemOneIff (φ.app _ Γ) g :=
  memOne (by rw [← φ.fintypeMatrix2, h.fn20, φ.app_top_eq_top])
    (by rw [← φ.appBotEqBot, ← φ.fintypeMatrix3, ← φ.app_eq_app, h.eq17, φ.appBotEqBot])

def paired (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.pullback (selMat R (Sum.elim (fun _ => a) fun _ => b))

theorem MemOneIff.mem_paired_one_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) {a b : μ} {x} :
    x ∈ (paired Γ a b).1 ↔ x b = f (x a) := Sub.mem_pullback_selMat_one.trans (h _)

theorem app_paired_eq_paired (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (paired Γ a b) = paired (φ.app _ Γ) a b := φ.fintypeMatrix3 _ Γ

def pullbackSelMatInrSubSmul (M : LatticeSystem.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.pullback (selMat R Sum.inr - r • selMat R Sum.inl) (⊥ : M.Sub Unit)

theorem memOne_pullbackSel_algebraMap_end (r : R) : MemOneIff (pullbackSelMatInrSubSmul M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [pullbackSelMatInrSubSmul, Sub.mem_pullback_one_iff_actOn_mem_one, actOn_sub_eq_actOn_sub_actOn, smul_eq_smul40, actOn_selMat_eq_comp, actOn_selMat_eq_comp, Sub.bot_sub_one_eq, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem app_pullbackSel_eq_pullbackSel2 (φ : M.Hom N) (r : R) : φ.app _ (pullbackSelMatInrSubSmul M r) = pullbackSelMatInrSubSmul N r := by
  rw [pullbackSelMatInrSubSmul, φ.fintypeMatrix3, φ.appBotEqBot, pullbackSelMatInrSubSmul]

def pairedZeroFin (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (paired Δ (0 : Fin 3) 1 ⊓ paired Γ 1 2).map (selMat R (Sum.elim (fun _ => 0) fun _ => 2))

theorem MemOneIff.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : MemOneIff Γ f) (hg : MemOneIff Δ g) :
    MemOneIff (pairedZeroFin Γ Δ) (f * g) := fun x => Sub.mem_map_selMat_one.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.mem_paired_one_iff.1 h₂).trans (congrArg f (hg.mem_paired_one_iff.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.mem_paired_one_iff.2 rfl, hf.mem_paired_one_iff.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem app_pairedZero_eq_pairedZero (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (pairedZeroFin Γ Δ) = pairedZeroFin (φ.app _ Γ) (φ.app _ Δ) := by
  rw [pairedZeroFin, φ.fintypeMatrix2, φ.app_eq_app, app_paired_eq_paired, app_paired_eq_paired, pairedZeroFin]

def pairedZeroFinOnePaired (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (paired Γ (0 : Fin 3) 1 ⊓ paired Δ 0 2).map
    (Matrix.fromRows (selMat R fun _ => 0) (selMat R (fun _ => 1) + selMat R fun _ => 2))

theorem MemOneIff.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : MemOneIff Γ f) (hg : MemOneIff Δ g) :
    MemOneIff (pairedZeroFinOnePaired Γ Δ) (f + g) := fun x => Sub.mem_map_one_iff_exists_mem_one.trans <| by
  simp only [actOn_fromRows_eq_elim, actOn_add_eq_actOn_add_actOn, actOn_selMat_eq_comp]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.mem_paired_one_iff.1 h₁) (hg.mem_paired_one_iff.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.mem_paired_one_iff.2 rfl, hg.mem_paired_one_iff.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem app_pairedZero_eq_pairedZero_app (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (pairedZeroFinOnePaired Γ Δ) = pairedZeroFinOnePaired (φ.app _ Γ) (φ.app _ Δ) := by
  rw [pairedZeroFinOnePaired, φ.fintypeMatrix2, φ.app_eq_app, app_paired_eq_paired, app_paired_eq_paired, pairedZeroFinOnePaired]

def pullbackSelMatInl (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.pullback (selMat R Sum.inl)).map (selMat R Sum.inr)
def pullbackSelMatInr (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.pullback (selMat R Sum.inr)).map (selMat R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem pullbackSel_one_eq_one_map (A : M.Sub ι) : (pullbackSelMatInl G A).1 = A.1.map F := Submodule.ext fun y => Sub.mem_map_selMat_one.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.mem_pullback_selMat_one.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.mem_pullback_selMat_one.2 hx⟩, rfl⟩⟩

theorem pullbackSel_one_eq_one (B : M.Sub κ) : (pullbackSelMatInr G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.mem_map_selMat_one.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.mem_pullback_selMat_one.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.mem_pullback_selMat_one.2 hy⟩, rfl⟩⟩
end

theorem app_pullbackSel_eq_pullbackSel_app (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (pullbackSelMatInl G A) = pullbackSelMatInl (φ.app _ G) (φ.app ι A) := by
  rw [pullbackSelMatInl, φ.fintypeMatrix2, φ.app_eq_app, φ.fintypeMatrix3, pullbackSelMatInl]

theorem app_pullbackSel_eq_pullbackSel (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (pullbackSelMatInr G B) = pullbackSelMatInr (φ.app _ G) (φ.app κ B) := by
  rw [pullbackSelMatInr, φ.fintypeMatrix2, φ.app_eq_app, φ.fintypeMatrix3, pullbackSelMatInr]

def infEqGtPairedInl (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => paired Γ (.inl i) (.inr i)

theorem MemOneIff.mem_infEq_one_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : MemOneIff Γ f) (x) :
    x ∈ (infEqGtPairedInl ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [infEqGtPairedInl, Sub.inf_one_eq_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.mem_paired_one_iff]
  exact funext_iff.symm

theorem app_infEq_eq_infEq (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (infEqGtPairedInl ι Γ) = infEqGtPairedInl ι (φ.app _ Γ) := by
  simp only [infEqGtPairedInl, φ.app_inf_eq_inf, app_paired_eq_paired]

def infEqGt (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => paired (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selMat R Sum.inl) (Matrix.fromCols 0 (selMat R Prod.fst).transpose))

theorem mem_infEq_one_iff_inr_eq_sum {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, MemOneIff (Γ k i) (f k i)) (x) :
    x ∈ (infEqGt Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, actOn M.W (selMat R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [actOn_eq_sum_smul, selMat, Fintype.sum_prod_type_right]
  simp only [infEqGt, Sub.mem_map_one_iff_exists_mem_one, Sub.inf_one_eq_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).mem_paired_one_iff, actOn_fromRows_eq_elim, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, actOn_selMat_eq_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem memOne_and_eq_iff {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    MemOneIff Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.pullback (selMat R Sum.inr) ⊓ B.pullback (selMat R Sum.inl - selMat R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.mem_pullback_selMat_one (by rw [SetLike.mem_coe, Sub.mem_pullback_one_iff_actOn_mem_one, actOn_sub_eq_actOn_sub_actOn, actOn_selMat_eq_comp, actOn_selMat_eq_comp])
  have total : Γ.map (selMat R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.mem_map_selMat_one.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.pullback (selMat R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.mem_pullback_selMat_one.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := memOne total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end CoreLib.NSMemOneIff
