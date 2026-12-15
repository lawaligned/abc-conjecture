module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.ModP.DilatransvectionMonoEq

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSEqAndEq
open ModP
variable {p m d : ℕ}

theorem reflTransGen {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : fn85 p m) (j : Fin d → ℕ) (l : Fin d) : VecPow p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • absEqGt g l

theorem gen_mem (g : fn85 p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ fn264 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem le_iff_gen_mem {g : fn85 p m} {j : Fin d → ℕ} {N : Struct50 p m} : fn264 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem zMod_pow_add_one6 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem eq_and_eq13 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : fn85 p m, carrierEqAbsAtTopSingle.Within h d ∧ ∀ l : Fin d, absEqGt h l = basisVec l - c l • basisVec l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (VecPow p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have imp2 : ∀ l : Fin d, ψ (basisVec l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have field35 : ∀ l, d ≤ l → ψ (basisVec l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (basisVec l₀)) := by simp [imp2, h₀]
  refine ⟨NSExistsSetZero.dilatransvectionMonoEq ψ (basisVec l₀) unit (eventually_atTop.2 ⟨d, field35⟩),
    NSExistsSetZero.within_dilatransvectionMono _ _ field35 (NSExistsSetZero.single_one_mem (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [absEqGt, NSExistsSetZero.dilatransvectionMono_one_eq_add, imp2, neg_smul, sub_eq_add_neg]

theorem within_and_gen_mul (g : fn85 p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : fn85 p m, carrierEqAbsAtTopSingle.Within h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, h6, hfr⟩ := eq_and_eq13 l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have one3 : ∀ l : Fin d, absEqGt (g * h) l = absEqGt g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • absEqGt g l₀ :=
    fun l => by rw [show absEqGt (g * h) l = g.1 (absEqGt h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, h6, fun l => ?_⟩
  rw [gen, one3, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem isUnit_or_zMod_pow (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : Struct50 p m} {v : VecPow p m}
omit [Fact p.Prime]

theorem sub_smul_mem (moveOneOffPart : N₁ ⋖ N) (fn94 : v ∈ N) (hv₁ : v ∉ N₁) {x : VecPow p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (moveOneOffPart.eq_or_eq lt.le (sup_le moveOneOffPart.le ((Submodule.span_singleton_le_iff_mem _ _).2 fn94))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem zMod_pow_add_one_smul_mem (moveOneOffPart : N₁ ⋖ N) (fn94 : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := sub_smul_mem moveOneOffPart (N.smul_mem _ fn94) hp fn94
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, zMod_pow_add_one6, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem zero_lt_and_eq {g : fn85 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : Struct50 p m} (moveOneOffPart : N₁ ⋖ fn264 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = fn264 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, zMod_pow_add_one6])
  set j' := Function.update j l₀ (j l₀ - 1)
  have statement_eq : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : fn264 g j' ≤ N₁ := le_iff_gen_mem.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ zMod_pow_add_one_smul_mem moveOneOffPart (gen_mem g j l)
    · exact (statement_eq l hl).symm ▸ h l hl
  have span : fn264 g j ≤ fn264 g j' ⊔ .span _ {gen g j l₀} := le_iff_gen_mem.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (statement_eq l hl ▸ gen_mem g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (moveOneOffPart.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases isUnit_or_zMod_pow c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (gen_mem g j' l₀))

theorem within_and_zero_lt {g : fn85 p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : Struct50 p m} (moveOneOffPart : N₁ ⋖ fn264 g j) :
    ∃ (h : fn85 p m) (l₀ : Fin d), carrierEqAbsAtTopSingle.Within h d ∧ 0 < j l₀ ∧ fn264 g j = fn264 (g * h) j ∧
      N₁ = fn264 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt le_iff_gen_mem.2 moveOneOffPart.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := sub_smul_mem moveOneOffPart (gen_mem g j l₀) h₀ (gen_mem g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ x2 x3 using choice
  obtain ⟨h, h6, hgen⟩ := within_and_gen_mul g hj l₀ χ (χ₀ l₀ rfl) x2
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have statement_eq : fn264 g j = fn264 (g * h) j := le_antisymm
    (le_iff_gen_mem.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (gen_mem _ j l) (Submodule.smul_mem _ _ (gen_mem _ j l₀)))
    (le_iff_gen_mem.2 fun l => hgen l ▸ sub_mem (gen_mem g j l) (Submodule.smul_mem _ _ (gen_mem g j l₀)))
  obtain ⟨pos, eq⟩ := zero_lt_and_eq hj (statement_eq ▸ moveOneOffPart) (fixed ▸ h₀) fun l hl => hgen l ▸ x3 l hl
  exact ⟨h, l₀, h6, pos, statement_eq, eq⟩

end CoreLib.JetTheory.NSEqAndEq
