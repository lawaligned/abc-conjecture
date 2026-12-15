module
public import Arithmetic.CoreLib.JetTheory.BigSumRangeEq
public import Arithmetic.CoreLib.JetTheory.DistEqGtPowLe
public import Arithmetic.CoreLib.MetricCone.InnerSmulEqInner

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP

theorem Cone.zeroZero2 {L : Type} [ValLattice L] (gen : Set (RFiltration L)) : ZeroZero {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.mem61 {L : Type} [ValLattice L] {gen 𝒦 : Set (RFiltration L)} (h : ZeroZero 𝒦) (sub : gen ⊆ 𝒦) {y : RFiltration L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} (S : ImpImp4 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : fn85 p m} {d : ℕ}

def Struct11 (g : fn85 p m) (d : ℕ) : Prop := field35 g d = field35 1 d ∧ (fn264 g fun _ : Fin d => m + 1) = low p m d

theorem struct52 (g : fn85 p m) : ∀ᶠ d in atTop, Struct11 g d := (eqEq_low_eq_low g).mono fun _ h => h.2

theorem Struct11.addMul_absEq_le_low (fn218 : Struct11 g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : addMul (ModP.absEqGt g l) j ≤ low p m d :=
  fn218.2 ▸ (addMul_le_addMul _ hj).trans (le_iSup (fun l : Fin d => addMul (ModP.absEqGt g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem Struct11.basisVec_mem_field (fn218 : Struct11 g d) {l : ℕ} (hl : d ≤ l) : basisVec l ∈ field35 g d :=
  fn218.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace ImpImp4

def eq32 (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : fn85 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (linFormDefOneDef ι (ModP.absEqGt g l))} x}

def fn90 (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fn85 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.eq32 γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.bigSumRangeEq γ lam ι m d}

variable [W.IsDense] (ok : IsValid p γ lam)
include ok

theorem existsFin_mem {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.existsFinImpLeAdd γ ι (fn264 g j) ∈ S.eq32 γ ι g d := by
  rw [S.existsFin_eq_bigSum ok.pf hj]
  exact (Cone.zeroZero2 _).bigSum fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem zeroMem2 : ZeroMemSmulGeZero (S.eq32 γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set (isUniform_eq_gt_linForm3 (ι := ι) g d)
  refine flat.zeroMem (Cone.zeroZero2 _) fun x hx => Cone.mem61 flat.zeroZero2 ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem pred60 {z : W.M.F} (hz : z ∈ S.eq32 γ ι g d) : Pred14 z := by
  obtain ⟨a, rfl⟩ := S.eq_eqGt3 ok.pf (isUniform_eq_gt_linForm3 (ι := ι) g d) hz
  exact S.pred_eqGt2 ok.pf (isUniform_eq_gt_linForm3 g d) a

theorem pred_existsFin_low_bigSum (fn218 : Struct11 g d) {z : W.M.F} (hz : z ∈ S.eq32 γ ι g d) :
    RFiltration.Pred64 (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) z := by
  have o := (S.opposite_existsFin_low_bigSum (ι := ι) ok m d).1
  refine Cone.mem61 (𝒦 := {z | RFiltration.Pred64 (S.existsFinImpLeAdd γ ι (low p m d)) (S.bigSumRangeEq γ lam ι m d) z})
    ⟨o.pred_iff_struct.2 (struct_zero3 _ _), fun c _ hx => o.pred_smul6 hx c, fun _ hx _ hy => o.pred83 hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.existsFin_addMul_eq_add ok.pf (existsAbs_absEq g l) hj]
  exact S.pred_existsFin_low_bigSum_lam_existsFin ok (fn218.addMul_absEq_le_low l hj)

theorem zeroMem_lam (fn218 : Struct11 g d) : ZeroMemSmulGeZero (S.fn90 γ lam ι g d) :=
  have o := (S.opposite_existsFin_low_bigSum (ι := ι) ok m d).1.symm
  (S.zeroMem2 ok).shift o fun _ hz => o.pred_iff_struct.1 (S.pred_existsFin_low_bigSum ok fn218 hz).symm

theorem pred61 (fn218 : Struct11 g d) {y : W.M.F} (hy : y ∈ S.fn90 γ lam ι g d) : Pred14 y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.existsFinImpLeAdd γ ι (low p m d) ∈ S.eq32 γ ι g d := fn218.2 ▸ S.existsFin_mem ok fun _ => le_rfl
  exact pred_smul4 (S.opposite_existsFin_low_bigSum ok m d).1 (S.pred_existsFin_low_bigSum ok fn218 hz)
    (fun a c => S.pred60 (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem existsFin_lam_mem_lam {N : Struct50 p m} (h : Struct42 g N) : ∀ᶠ d in atTop, S.existsFinExistsLe γ lam ι N ∈ S.fn90 γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [struct52 g, eventually_ge_atTop d₀] with d fn218 hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.existsFin_mem ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.existsFin_lam_eq_existsFin2 (aux318 g j), ← eq_fin_eq_gt_lt_zero hd, MetricCone.zero_ge_zero_smul, zero_eq]
  · refine ⟨_, S.existsFin_mem ok (bound _ le_rfl), 1, ?_⟩
    rw [field_eq_fin_eq hd, S.existsFin_lam_eq_existsFin_low_bigSum_lam ok fun l hl => Submodule.mem_sup_right (fn218.basisVec_mem_field hl), ← fn218.2,
      field_fin_eq_gt (bound _ le_rfl), one_smul]

theorem mem_lam {y : W.M.F} (h : Cone (S.existsFinExistsLe γ lam ι '' {N | Struct42 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.fn90 γ lam ι g d := by
  have flat := (struct52 g).mono fun d fn218 => S.zeroMem_lam (ι := ι) ok fn218
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.existsFin_lam_mem_lam ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end ImpImp4
end CoreLib.JetTheory
