module

public import Arithmetic.CoreLib.ModP.EqvIsUniformImp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
namespace NSExistsSetZero

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def ExistsSetZeroMem (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, ZeroMemSmulGeZero 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem bigSum_empty_eq_zero (u : σ → X) : bigSum ∅ u = 0 := by simp [bigSum]
theorem bigSum_eq4 (a : σ) (u : σ → X) : bigSum {a} u = u a := by simp [bigSum]
theorem bigSum_eq_bigSum4 (h : ∀ i ∈ s, u i = v i) : bigSum s u = bigSum s v := by
  rw [bigSum, bigSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem ExistsSetZeroMem.mono (h : ExistsSetZeroMem s u) (ht : t ⊆ s) : ExistsSetZeroMem t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem ExistsSetZeroMem.insert2 [DecidableEq σ] {a : σ} (h : ExistsSetZeroMem (insert a s) u) (ha : a ∉ s) :
    bigSum (insert a s) u = u a ⊞₂ bigSum s u := h.elim fun _ h => bigSum_insert_eq_bigSum h.1 ha h.2
theorem ExistsSetZeroMem.erase [DecidableEq σ] {a : σ} (h : ExistsSetZeroMem s u) (ha : a ∈ s) :
    bigSum s u = u a ⊞₂ bigSum (s.erase a) u := by
  rw [← ExistsSetZeroMem.insert2 (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem ExistsSetZeroMem.bigSum_eq_bigSum_erase2 [DecidableEq σ] {a b : σ} (h : ExistsSetZeroMem s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    bigSum s u = (u a ⊞₂ u b) ⊞₂ bigSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.eq520 (mem a ha) (mem b hb) (ZeroZero.bigSum ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem ExistsSetZeroMem.map {s : Finset τ} (e : τ ↪ σ) (h : ExistsSetZeroMem (s.map e) u) : bigSum (s.map e) u = bigSum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, bigSum_empty_eq_zero, bigSum_empty_eq_zero]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [bigSum_insert_eq_bigSum flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      bigSum_insert_eq_bigSum (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem ExistsSetZeroMem.coe (h : ExistsSetZeroMem s u) : bigSum s u = bigSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact ExistsSetZeroMem.map _ (e.symm ▸ h)
theorem bigSum_eq3 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : bigSum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), zero_eq10,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | h6
      · rw [List.map_cons, List.foldr_cons, zero l hb, zero_eq, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right h6, zero_eq10, ih hl (by simpa [h6.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : FieldSystem K} {σ Γ : Type} {Z : σ → Omega → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem inPolar_zero : InPolar (0 : W.M.F) := fun p _ => (inner__zero_eq_zero4 p).le
structure InPolarBoxInPolar (E : Omega → Γ) (x x' : W.M.F) : Prop where
  inPolar : InPolar x
  inPolar2 : InPolar x'
  box : InPolar (x ⊞₂ x')
  fix : DependsOnRV E x
  fix' : DependsOnRV E x'
theorem InPolarBoxInPolar.symm {E : Omega → Γ} {x x' : W.M.F} (h : InPolarBoxInPolar E x x') : InPolarBoxInPolar E x' x :=
  ⟨h.inPolar2, h.inPolar, eq70 x x' ▸ h.box, h.fix', h.fix⟩
theorem inPolar_zero2 {E : Omega → Γ} {x : W.M.F} (h : InPolar x) (hx : DependsOnRV E x) : InPolarBoxInPolar E x 0 :=
  ⟨h, inPolar_zero, by rwa [zero_eq], hx, (zeroZero_abs_dependsOnRV_and E).1.zero⟩
theorem inPolar8 {E : Omega → Γ} {x : W.M.F} (h : InPolar x) (hx : DependsOnRV E x) : InPolarBoxInPolar E x x :=
  ⟨h, h, by simpa [← smul_eq_add_smul5] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem existsSet (eqGt5 : LocAndPrOf fun i : s => Z i) (hx : ∀ i ∈ s, InPolar (x i) ∧ DependsOnRV (Z i) (x i)) : ExistsSetZeroMem s x :=
  let ⟨𝒦, flat, mem, _⟩ := zeroMem_and_mem_and_mem_inPolar eqGt5 (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem inPolar_bigSum_and_inner_ (eqGt5 : LocAndPrOf fun i : s => Z i) (hx : ∀ i ∈ s, InPolarBoxInPolar (Z i) (x i) (x' i)) :
    InPolar (bigSum s x) ∧ inner_ (bigSum s x) (bigSum s x') = ∑ i ∈ s, inner_ (x i) (x' i) ∧
      bigSum s x ⊞₂ bigSum s x' = bigSum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.piProd eqGt5.1
  obtain ⟨E, -, ind⟩ := isUniform_and_indep_of_exists_omega Unit loc
  have flat := fun i : s => zeroMem_abs_exists_ge (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, InPolar y ∧ DependsOnRV (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨inPolar_smul n n' n'' (fun p hp => ⟨n.inner__eq_zero3 (f.existsSupported (eqGt5.1 i)) hp, n'.inner__eq_zero3 (f'.existsSupported (eqGt5.1 i)) hp⟩) a b,
      (zeroZero_abs_dependsOnRV_and _).1.box _ ((zeroZero_abs_dependsOnRV_and _).1.smul a _ f) _ ((zeroZero_abs_dependsOnRV_and _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := inPolar_bigSum_univ_and_dist_bigSum_univ eqGt5 ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (zeroZero_abs_dependsOnRV_and E).1.zero (zeroZero_abs_dependsOnRV_and E).1.zero
  rw [(existsSet eqGt5 fun i hi => ⟨(hx i hi).inPolar, (hx i hi).fix⟩).coe,
    (existsSet eqGt5 fun i hi => ⟨(hx i hi).inPolar2, (hx i hi).fix'⟩).coe,
    (existsSet eqGt5 (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (zeroZero_abs_dependsOnRV_and _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem inner__bigSum_eq_inner_ [DecidableEq σ] (eqGt5 : LocAndPrOf fun i : s => Z i) (hx : ∀ i ∈ s, InPolar (x i) ∧ DependsOnRV (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : InPolarBoxInPolar (Z a) (x a) y) : inner_ (bigSum s x) y = inner_ (x a) y ∧
      bigSum s x ⊞₂ y = bigSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := inPolar_bigSum_and_inner_ eqGt5 (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, inPolar_zero2 (hx i hi).1 (hx i hi).2]
  rw [bigSum_eq3 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (bigSum_eq_bigSum4 fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, inner__zero_eq_zero3], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], zero_eq _]

end NSExistsSetZero
end CoreLib.ModP
