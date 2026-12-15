module
public import Arithmetic.CoreLib.JetTheory.LinFormDefOneDef
import Arithmetic.CoreLib.NSAbsFinEq.IsUniformEqGtCoordOf

@[expose] public section
noncomputable section
namespace CoreLib.JetTheory
open ModP
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → Omega → ZMod (p ^ n)}

theorem isUniform_eq_gt_truncMod {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → Omega → ZMod (p ^ n)}
    (hE : IsUniform fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : IsUniform fun ω α => truncMod p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (cardDiv2
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [truncMod_eq_castHom_pow_dvd_pow_zMod_pow (hk _)]
  exact this

theorem isUniform_unit_eq_gt (hE : IsUniform fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    IsUniform fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (cardDiv2 (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem isUniform_unit_eq_gt_true (hE : IsUniform fun ω α => E α ω) (β : σ) : IsUniform fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (cardDiv2 (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem and_permute {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : IsUniform fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : Ren), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, permute g (coordOf (p ^ (j β + 1)) (ι β (Bool.toNat b))) = truncMod p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := NSAbsFinEq.NSAux24.isUniform_eq_gt_coordOf (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have h6 := isUniform_eq_gt_truncMod hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 h6.1 (NSImpFinSize.eqGt32 names h6)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_rangeImage {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (rangeImageEq q ι d) (rangeImageEq q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem existsAbs {a : VecPow p m} {l : ℕ} (h : a l = 1) : ExistsAbsEqZero a := by
  refine existsAbs_iff_mapRange_ne.2 fun e => (isUnit_iff_pDigit_zero (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem existsAbs_basisVec_zero_add (y : ZMod (p ^ (m + 1))) : ExistsAbsEqZero (basisVec 0 + y • basisVec 1 : VecPow p m) :=
  existsAbs (l := 0) (by simp)
theorem existsAbs_basisVec_one_vecPow : ExistsAbsEqZero (basisVec 1 : VecPow p m) := existsAbs (l := 1) (by simp)

end CoreLib.JetTheory
