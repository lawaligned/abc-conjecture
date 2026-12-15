module

public import Arithmetic.CoreLib.JetTheory.SupportedTheoremSet

@[expose] public section

open Filter Finsupp
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ}

abbrev eq_gt_eq_gt2 (p m : ℕ) (r : ℕ → ℕ) : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m := Finsupp.lmapDomain _ _ r

theorem eqGt_basisVec_eq_basisVec (r : ℕ → ℕ) (l : ℕ) : eq_gt_eq_gt2 p m r (basisVec l) = basisVec (r l) := Finsupp.mapDomain_single

theorem eqGt_comp_eqGt_eq_eqGt_comp (r r' : ℕ → ℕ) : eq_gt_eq_gt2 p m r ∘ₗ eq_gt_eq_gt2 p m r' = eq_gt_eq_gt2 p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem eqGt_comp_eqGt_eq {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : eq_gt_eq_gt2 p m r ∘ₗ eq_gt_eq_gt2 p m r' = LinearMap.id := by
  rw [eqGt_comp_eqGt_eq_eqGt_comp, show r ∘ r' = id from funext h, eq_gt_eq_gt2, Finsupp.lmapDomain_id]

theorem map_eqGt_le_supportedTheorem {B : Struct50 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ supportedTheoremSet p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (eq_gt_eq_gt2 p m r) ≤ supportedTheoremSet p m T :=
  (Submodule.map_mono hB).trans (supportedTheorem_map_le fun l hl => eqGt_basisVec_eq_basisVec r l ▸ basisVec_vecPow_mem_supportedTheorem (h l hl))

theorem le_supportedTheorem_univ (B : Struct50 p m) : B ≤ supportedTheoremSet p m Set.univ := fun _ _ => eq_zero_of_mem_supportedTheorem.2 fun _ h => absurd trivial h

theorem mem_supportedTheorem_inter_iff {S T : Set ℕ} {v : VecPow p m} : v ∈ supportedTheoremSet p m (S ∩ T) ↔ v ∈ supportedTheoremSet p m S ∧ v ∈ supportedTheoremSet p m T := by
  rw [supportedTheoremSet, Finsupp.supported_inter, Submodule.mem_inf]

def Eq6 (f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVec l) ∈ supportedTheoremSet p m {l' | w' l' = w l}

theorem eqGt36 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : Eq6 (eq_gt_eq_gt2 p m r) w w' :=
  fun l => eqGt_basisVec_eq_basisVec (p := p) (m := m) r l ▸ basisVec_vecPow_mem_supportedTheorem (h l)

theorem Eq6.aux36 {f g : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} {w w' : ℕ → ℤ} (hf : Eq6 f w w') (hg : Eq6 g w w') :
    Eq6 (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem Eq6.smul {f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m} {w w' : ℕ → ℤ} (hf : Eq6 f w w')
    (c : ZMod (p ^ (m + 1))) : Eq6 (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} {X : ActSysActionStruct m Ω κ}

namespace ActSysActionStruct
variable (X) in
def AbsAbs (w : ℕ → ℤ) (B : Struct50 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ supportedTheoremSet p m {l | k l = w l} → X.ExistsAtToLpUnit k B

namespace AbsAbs
variable {w w' : ℕ → ℤ} {B B' : Struct50 p m} {f : VecPow p m →ₗ[ZMod (p ^ (m + 1))] VecPow p m}

theorem ofData {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ supportedTheoremSet p m {l | k l = w l}) (h : X.ExistsAtToLpUnit k B) : X.AbsAbs w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ fn94 =>
    supportedTheorem_le_supportedTheorem (fun _ hl => hl.1.trans hl.2.symm) (mem_supportedTheorem_inter_iff.2 ⟨e fn94, e' fn94⟩)⟩

theorem absAbs2 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.ExistsAtToLpUnit k B) : X.AbsAbs k B :=
  ofData hB (fun _ _ => eq_zero_of_mem_supportedTheorem.2 fun _ hl => absurd rfl hl) h

theorem existsAt3 {k : ℕ →₀ ℤ} (h : X.AbsAbs k B) : X.ExistsAtToLpUnit k B := h.2 k fun _ _ => eq_zero_of_mem_supportedTheorem.2 fun _ hl => absurd rfl hl

theorem congr (h : X.AbsAbs w B) (e : B ≤ supportedTheoremSet p m {l | w l = w' l}) : X.AbsAbs w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ fn94 =>
    supportedTheorem_le_supportedTheorem (fun _ hl => hl.1.trans hl.2.symm) (mem_supportedTheorem_inter_iff.2 ⟨e' fn94, e fn94⟩)⟩

theorem fn14 (hB : B.FG) {c : ℤ} (e : B ≤ supportedTheoremSet p m {l | w l = c}) : X.AbsAbs w B :=
  ⟨hB, fun _ e' => .existsAt5 (.inl hB) <| pred46 (c := c) fun _ fn94 =>
    supportedTheorem_le_supportedTheorem (fun _ hl => hl.1.trans hl.2) (mem_supportedTheorem_inter_iff.2 ⟨e' fn94, e fn94⟩)⟩

theorem bot_bot : X.AbsAbs w ⊥ := fn14 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.AbsAbs w B) (h' : X.AbsAbs w' B) : X.AbsAbs (w + w') B := by
  obtain ⟨s, hs⟩ := le_supportedTheorem h.1
  obtain ⟨k, hk⟩ := of_exists3 s w
  obtain ⟨k', hk'⟩ := of_exists3 s w'
  refine ofData h.1 (hs.trans (supportedTheorem_le_supportedTheorem fun l hl => ?_))
    ((h.2 k (hs.trans (supportedTheorem_le_supportedTheorem hk))).add (h'.2 k' (hs.trans (supportedTheorem_le_supportedTheorem hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem zero3 (h : X.AbsAbs w B) (T : Set ℕ) : X.AbsAbs w (B ⊓ supportedTheoremSet p m T) := by
  classical
  obtain ⟨s, hs⟩ := le_supportedTheorem h.1
  obtain ⟨k, hk⟩ := of_exists3 s w
  have e : B ⊓ supportedTheoremSet p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ supportedTheoremSet p m T := by
    refine le_antisymm (fun v fn94 => ⟨fn94.1, ?_⟩) (inf_le_inf_left _ (supportedTheorem_le_supportedTheorem fun l hl => by simp [hl]))
    refine supportedTheorem_le_supportedTheorem (fun l hl => ?_) (mem_supportedTheorem_inter_iff.2 ⟨hs fn94.1, fn94.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact ofData (aux187 h.1 inf_le_left) (inf_le_left.trans (hs.trans (supportedTheorem_le_supportedTheorem hk)))
    (e ▸ (h.2 k (hs.trans (supportedTheorem_le_supportedTheorem hk))).zero3 h.1 _)

theorem map2 (h : X.AbsAbs w B) {s t : Finset ℕ} (hs : B ≤ supportedTheoremSet p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVec l) ∈ supportedTheoremSet p m (t ∩ {l' | w l' = w l})) : X.AbsAbs w (B.map f) := by
  obtain ⟨k, hk⟩ := of_exists3 (s ∪ t) w
  have h6 : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have h8 : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine ofData (h.1.map f) ((Submodule.map_mono hs).trans (supportedTheorem_map_le fun l hl => ?_))
    (ExistsAtToLpUnit.map2 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (supportedTheorem_le_supportedTheorem h6))))
  · exact supportedTheorem_le_supportedTheorem (fun l' hl' => h8 l' hl'.1) (hf l hl)
  · exact supportedTheorem_le_supportedTheorem (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact supportedTheorem_le_supportedTheorem (fun l' hl' => (h8 l' hl'.1).trans (hl'.2.trans (h6 l hl).symm)) (hf l hl)

theorem absAbs_map (h : X.AbsAbs w B) {s t : Finset ℕ} (hs : B ≤ supportedTheoremSet p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVec l) ∈ supportedTheoremSet p m (t ∩ {l' | w' l' = w l})) : X.AbsAbs w' (B.map f) := by
  have h₁ : X.AbsAbs (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (supportedTheorem_le_supportedTheorem fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.map2 hs d fun l hl => supportedTheorem_le_supportedTheorem ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (supportedTheorem_map_le fun l hl => supportedTheorem_le_supportedTheorem (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.AbsAbs w B) (hf : Eq6 f w w') : X.AbsAbs w' (B.map f) := by
  obtain ⟨s, hs⟩ := le_supportedTheorem h.1
  set t := s.biUnion fun l => (f (basisVec l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.AbsAbs (fun l => w (l - N)) (B.map (eq_gt_eq_gt2 p m (· + N))) :=
    h.absAbs_map hs (d s Finset.subset_union_left) fun l hl => eqGt_basisVec_eq_basisVec (p := p) (m := m) (· + N) l ▸
      basisVec_vecPow_mem_supportedTheorem ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.AbsAbs w' ((B.map (eq_gt_eq_gt2 p m (· + N))).map (f ∘ₗ eq_gt_eq_gt2 p m (· - N))) := by
    refine h₁.absAbs_map (s := s.image (· + N)) (map_eqGt_le_supportedTheorem hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, eqGt_basisVec_eq_basisVec, Nat.add_sub_cancel]
    exact mem_supportedTheorem_inter_iff.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (basisVec l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, eqGt_comp_eqGt_eq (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem absAbs (h : X.AbsAbs w B) (h' : X.AbsAbs w B') (d : Disjoint B B') : X.AbsAbs w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => ExistsAtToLpUnit.aux20 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem aux20 (h : X.AbsAbs w B) (h' : X.AbsAbs w B') : X.AbsAbs w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.AbsAbs (fun l => w (l / 2)) (B.map (eq_gt_eq_gt2 p m (2 * ·))) := h.map (eqGt36 fun l => by rw [e₀])
  have h₁ : X.AbsAbs (fun l => w (l / 2)) (B'.map (eq_gt_eq_gt2 p m (2 * · + 1))) := h'.map (eqGt36 fun l => by rw [e₁])
  have d : Disjoint (B.map (eq_gt_eq_gt2 p m (2 * ·))) (B'.map (eq_gt_eq_gt2 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (map_eqGt_le_supportedTheorem (le_supportedTheorem_univ B) fun l _ => show 2 * l % 2 = 0 by omega)
      (map_eqGt_le_supportedTheorem (le_supportedTheorem_univ B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.absAbs h₁ d).map (w' := w) (eqGt36 (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, eqGt_comp_eqGt_eq e₀, eqGt_comp_eqGt_eq e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem absAbs_supportedTheorem (s : Finset ℕ) : X.AbsAbs w (supportedTheoremSet p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [supportedTheoremSet] using bot_bot
  | insert a s _ ih =>
    have e : supportedTheoremSet p m (insert a s : Finset ℕ) = fn287 (basisVec a) ⊔ supportedTheoremSet p m s := by
      rw [supportedTheoremSet, supportedTheoremSet, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (fn14 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVec_vecPow_mem_supportedTheorem rfl))).aux20 ih
end AbsAbs
end ActSysActionStruct
end CoreLib.JetTheory
