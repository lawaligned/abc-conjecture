module

public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports2

@[expose] public section

noncomputable section
namespace CoreLib.ModP.NSOneAndImp

variable {Γ Δ : Type}

theorem ofCoords_iff_mem_eq {I : Finset CoordIdx} {ω ω' : Omega} : ofCoords I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem offPart_iff_not_mem_eq {I : Finset CoordIdx} {ω ω' : Omega} : offPart I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem eq_of_renaming_iff {g : Equiv.Perm Omega} {I : Finset CoordIdx} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, ofCoords_iff_mem_eq, offPart_iff_not_mem_eq]

theorem permute_mul_eq_permute (g h : Ren) (Z : Omega → Γ) : permute (g * h) Z = permute g (permute h Z) := rfl

theorem permute_one_eq (Z : Omega → Γ) : permute 1 Z = Z := rfl

theorem permute_inv_permute_eq (g : Ren) (Z : Omega → Γ) : permute g⁻¹ (permute g Z) = Z := by
  rw [← permute_mul_eq_permute, inv_mul_cancel, permute_one_eq]

theorem permute_paired_eq_paired (g : Ren) (Z : Omega → Γ) (Z' : Omega → Δ) : permute g (paired Z Z') = paired (permute g Z) (permute g Z') := rfl

theorem permute_eq6 {Z : Omega → Γ} {Z' : Omega → Δ} (eqGt5 : FactorsThru Z Z') {g : Ren} (hg : permute g Z' = Z') :
    permute g Z = Z := funext fun ω => eqGt5 _ _ (congrFun hg ω)

theorem factorsThru_coordsOn {Z : Omega → Γ} {I : Finset CoordIdx} (eqGt5 : DependsOn Z (I : Set CoordIdx)) : FactorsThru Z (coordsOn I) :=
  fun _ _ h => eqGt5 fun n hn => congrFun h ⟨n, hn⟩

theorem dependsOn_coordsOn_set_coordIdx (I : Finset CoordIdx) : DependsOn (coordsOn I) (I : Set CoordIdx) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem dependsOn2 {Z : Omega → Γ} {Z' : Omega → Δ} (eqGt5 : FactorsThru Z Z') {I : Set CoordIdx} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => eqGt5 _ _ (h e)

theorem dependsOn_paired_coordIdx_set_coordIdx {Z : Omega → Γ} {Z' : Omega → Δ} {I I' : Finset CoordIdx} (h : DependsOn Z (I : Set CoordIdx))
    (h' : DependsOn Z' (I' : Set CoordIdx)) : DependsOn (paired Z Z') ((I ∪ I' : Finset CoordIdx) : Set CoordIdx) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem mul_eq_mul4 {g h : Ren} {I I' : Finset CoordIdx} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := eq_of_renaming_iff.1 hg
  obtain ⟨h₁, h₂⟩ := eq_of_renaming_iff.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def OneAndImp (Y Y' : VarT CoordIdx) (g : Ren) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem oneAnd_ofCoords_offPart_iff {I : Finset CoordIdx} {g : Ren} :
    OneAndImp (ofCoords I) (offPart I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [OneAndImp, ofCoords_iff_mem_eq, offPart_iff_not_mem_eq]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, tendstoAtTop⟩ := g.2
    obtain ⟨g₁, g₂⟩ := eq_of_renaming_iff.1 tendstoAtTop
    refine ⟨J \ I, eq_of_renaming_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨x2, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : Omega := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n x2
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := eq_of_renaming_iff.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem oneAnd_move_one_move {Y Y' : VarT CoordIdx} (k g : Ren) :
    OneAndImp (Y.move k.1) (Y'.move k.1) g ↔ OneAndImp Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem renaming_inv_mul {σ g : Ren} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = eqOneSymm τ) {I' I'' : Finset CoordIdx}
    (hI : ∀ n, n ∈ I'' ↔ oneDefEqOne τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := eq_of_renaming_iff.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (eqOneSymm τ ω) (oneDefEqOne τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine eq_of_renaming_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((eqOneSymm τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : oneDefEqOne τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem disjoint_i'' {σ g : Ren} {J J' : Finset CoordIdx} (hσ : ExistsImpPerm σ J J') {I' : Finset CoordIdx} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (oneDefEqOne τ) ↔ oneDefEqOne τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, renaming_inv_mul hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn tendstoAtTop => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ tendstoAtTop
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have tendstoAtTop := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n tendstoAtTop.1 tendstoAtTop.2 ▸ (mem n).1 hn'

end CoreLib.ModP.NSOneAndImp
