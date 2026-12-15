module

public import Arithmetic.CoreLib.JetTheory.ExistsAtToLpUnit
public import Arithmetic.CoreLib.JetTheory.DilatransvectionMonoLapplyOne

@[expose] public section

open Filter Finsupp
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ}

abbrev supportedTheoremSet (p m : ℕ) (S : Set ℕ) : Struct50 p m := Finsupp.supported _ _ S

theorem eq_zero_of_mem_supportedTheorem {S : Set ℕ} {v : VecPow p m} : v ∈ supportedTheoremSet p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem basisVec_vecPow_mem_supportedTheorem {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVec l : VecPow p m) ∈ supportedTheoremSet p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supportedTheorem_le_supportedTheorem {S T : Set ℕ} (h : S ⊆ T) : supportedTheoremSet p m S ≤ supportedTheoremSet p m T := Finsupp.supported_mono h

theorem supportedTheorem_map_le {S : Set ℕ} {f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} {N : Struct50 p m}
    (h : ∀ l ∈ S, f (basisVec l) ∈ N) : (supportedTheoremSet p m S).map f ≤ N := by
  rw [supportedTheoremSet, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem map_eq_map2 {B : Struct50 p m} {f g : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem le_supportedTheorem {B : Struct50 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ supportedTheoremSet p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v fn94 => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support fn94))

theorem of_exists3 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def fn79 (S : Set ℕ) [DecidablePred (· ∈ S)] : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem eq_mem_zero (S : Set ℕ) [DecidablePred (· ∈ S)] (v : VecPow p m) (l : ℕ) :
    fn79 S v l = if l ∈ S then v l else 0 := rfl

theorem eq379 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VecPow p m} (h : v ∈ supportedTheoremSet p m S) : fn79 S v = v := by
  ext l
  rw [eq_mem_zero]
  split_ifs with hl
  · rfl
  · exact (eq_zero_of_mem_supportedTheorem.1 h l hl).symm

theorem eq_zero84 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VecPow p m} (h : v ∈ supportedTheoremSet p m Sᶜ) : fn79 S v = 0 := by
  ext l
  rw [eq_mem_zero]
  split_ifs with hl
  · exact eq_zero_of_mem_supportedTheorem.1 h l (not_not.2 hl)
  · rfl

theorem subLsingle_eq_zero (a : ℕ) (v : VecPow p m) (l : ℕ) : subLsingleComp a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [subLsingleComp, h]

def addInvFunEq (φ : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) :
    fn85 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change basisVec l + φ (basisVec l) = basisVec l
      rw [hl, add_zero]⟩

theorem eqEq_addInv {φ : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVec l) ∈ supportedAbsEq p m k (k l)) :
    EqEqSupportedAbsEq (addInvFunEq φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ supportedAbsEq p m k c, φ v ∈ supportedAbsEq p m k c := fun v fn94 =>
    supportedTheorem_map_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, fn94, rfl⟩
  refine le_antisymm ?_ fun v fn94 => ⟨v - φ v, sub_mem fn94 (hφ v fn94), ?_⟩
  · rintro _ ⟨v, fn94, rfl⟩
    exact add_mem fn94 (hφ v fn94)
  · exact (addInvFunEq φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} {X : ActSysActionStruct m Ω κ}

theorem aux187 {N N' : Struct50 p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace ActSysActionStruct
namespace ExistsAtToLpUnit
variable {k k' : ℕ →₀ ℤ} {B : Struct50 p m}

theorem congr (hB : B.FG) (e : B ≤ supportedTheoremSet p m {l | k l = k' l}) (h : X.ExistsAtToLpUnit k B) : X.ExistsAtToLpUnit k' B := by
  have h0 : X.ExistsAtToLpUnit (k' - k) B := existsAt5 (.inl hB) <| pred46 (c := 0) <|
    e.trans <| supportedTheorem_le_supportedTheorem fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem fn8 (hB : B.FG) (h : X.ExistsAtToLpUnit k B) (s : Finset ℕ) : X.ExistsAtToLpUnit k (B.map (fn79 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (fn79 (↑(∅ : Finset ℕ))ᶜ : VecPow p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [eq_mem_zero]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (fn79 (↑(insert a s))ᶜ : VecPow p m →ₗ[_] _) = subLsingleComp a ∘ₗ fn79 (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [eq_mem_zero, subLsingle_eq_zero, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine eq_zero_of_mem_supportedTheorem.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [subLsingle_eq_zero, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem zero3 (hB : B.FG) (h : X.ExistsAtToLpUnit k B) (s : Finset ℕ) : X.ExistsAtToLpUnit k (B ⊓ supportedTheoremSet p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [supportedTheoremSet] using h
  | insert a s _ ih =>
    have e : B ⊓ supportedTheoremSet p m (↑(insert a s))ᶜ = B ⊓ supportedTheoremSet p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, eq_zero_of_mem_supportedTheorem, mem_one_iff_eq_zero, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.aux41 (aux187 hB inf_le_left) a).congr (aux187 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, fn94⟩
    refine eq_zero_of_mem_supportedTheorem.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ mem_one_iff_eq_zero.1 fn94
    · exact absurd (Finsupp.erase_ne hla) hl

theorem map2 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ supportedTheoremSet p m s) {f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m}
    (hf : ∀ l ∈ s, f (basisVec l) ∈ supportedTheoremSet p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (basisVec l) ∈ supportedAbsEq p m k (k l)) (h : X.ExistsAtToLpUnit k B) :
    X.ExistsAtToLpUnit k (B.map f) := by
  set φ : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m := f ∘ₗ fn79 (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (basisVec l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, eq_zero84 (basisVec_vecPow_mem_supportedTheorem hl), map_zero]
  have on : ∀ v ∈ supportedTheoremSet p m s, φ v = f v := fun v fn94 => by rw [hφ, LinearMap.comp_apply, eq379 fn94]
  have im : ∀ v, φ v ∈ supportedTheoremSet p m (↑s)ᶜ := fun v =>
    supportedTheorem_map_le hf ⟨fn79 (↑s) v, eq_zero_of_mem_supportedTheorem.2 fun l hl => by rw [eq_mem_zero, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, eq_zero84 (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (basisVec l) ∈ supportedAbsEq p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (basisVec_vecPow_mem_supportedTheorem hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.ExistsAtToLpUnit k ((B.map (LinearMap.id + φ)).map (fn79 (↑s)ᶜ)) :=
    (h.map (eqEq_addInv h2 h0 hk') (.inl hB)).fn8 (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine map_eq_map2 (fun v fn94 => ?_) ▸ key
  change fn79 (↑s)ᶜ (v + φ v) = f v
  rw [map_add, eq379 (im v), eq_zero84 (by simpa using hs fn94), zero_add, on v (hs fn94)]
end ExistsAtToLpUnit
end ActSysActionStruct
end CoreLib.JetTheory
