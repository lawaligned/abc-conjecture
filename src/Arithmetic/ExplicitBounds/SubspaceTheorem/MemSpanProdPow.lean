import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib.JetTheory.Jet MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem wtLE_dep_one_le_wtLE_dep_one {γ γ' : ℝ} (h : γ ≤ γ') : wtLE p dep K 1 γ ≤ wtLE p dep K 1 γ' :=
  fun _ hQ => mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hQ a ha).trans h

private theorem alg_dep_mem_wtLE_dep_one {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : Alg K dep) ∈ wtLE p dep K 1 γ := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [wdeg] using hγ

private theorem prod_mem_wtLE_dep_one_sum_mem {α : Type} (s : Finset α) (f : α → Alg K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ wtLE p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ wtLE p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using alg_dep_mem_wtLE_dep_one p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_wtLE_dep_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

private theorem mul_mem_mul_wtLE_dep_one (J : Submodule K (Alg K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z
    y : Alg K dep}
    (hz : z ∈ wtLE p dep K 1 e) (hy : y ∈ J * wtLE p dep K 1 D) : z * y ∈ J * wtLE p dep K 1 D' := by
  have tendstoAtTop : J * wtLE p dep K 1 D ≤ (J * wtLE p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (wtLE_dep_one_le_wtLE_dep_one p hle (mul_mem_wtLE_dep_add hq hz))
  exact Submodule.mem_comap.1 (tendstoAtTop hy)

theorem mem_span_prod_pow {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (Alg K
    dep))
    (v A : τ → Alg K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (fn94 : ∀ g, v g ∈ wtLE p dep K 1 1)
    (hA : ∀ g, A g ∈ wtLE p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : Alg K dep} {D : ℝ}
    (hP0 : P ∈ wtLE p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * wtLE p dep K 1 D ⊔ J * wtLE p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * wtLE p dep K 1 (D + Fintype.card τ * T * (1 + ∑
        g, G g)) ⊔
      J * wtLE p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have h6 : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, h8⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← h8]
  have h9 : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [h8]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have h10 : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   h10 (wtLE_dep_one_le_wtLE_dep_one p h9 (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, h11⟩ : ∃ W : τ → Alg K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' :=
      ⟨_, rfl⟩
  obtain ⟨S, h14⟩ : ∃ S : Alg K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have h15 : S - C c ∈ J := by rw [h14, h11]; exact hrel
  have h16 : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [h11]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ wtLE p dep K 1 (L - 1) := by
    intro g
    rw [h11]
    refine wtLE_dep_one_le_wtLE_dep_one p ?_ (prod_mem_wtLE_dep_one_sum_mem p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => pow_mem_wtLE_dep (fn94 g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have h17 : ∀ g, A g * W g ∈ wtLE p dep K 1 L := by
    intro g
    have h := mul_mem_wtLE_dep_add (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ wtLE p dep K 1 L := by rw [h14]; exact sum_mem fun g _ => h17 g
  obtain ⟨R, h18⟩ : ∃ R : Alg K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have h19 : R * (S - C c) = S ^ n - C c ^ n := by rw [h18]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ wtLE p dep K 1 (n * L) := by
    rw [h18]
    refine sum_mem fun i hi => ?_
    have h1 := mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hS i) (alg_dep_mem_wtLE_dep_one p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine wtLE_dep_one_le_wtLE_dep_one p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have tendstoAtTop : (S ^ n - C c ^ n) * P ∈ J * wtLE p dep K 1 e := by
    rw [← h19, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul h15 (wtLE_dep_one_le_wtLE_dep_one p (by rw [h8]; linarith) (mul_mem_wtLE_dep_add hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * wtLE p dep K 1 e ⊔ J * wtLE p dep
      K 1 e := by
    rw [h14, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, x2, h20⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (x2 hi)).2
    have h22 : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← h20, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [h20, Fintype.card_fin] at h
      exact_mod_cast h
    have h24 : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have h25 : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg T)
    have hQ := prod_mem_wtLE_dep_one_sum_mem p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => h17 (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, h22]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, h26⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← h26, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by
              rw [pow_mul]; ring, h16 g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, wtLE_dep_one_le_wtLE_dep_one p ?_ (mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep
          (hA g) T) hQ) hq), rfl⟩
      rw [h8]; linarith
    · exact mul_mem_mul_wtLE_dep_one p J (by rw [h8]; linarith) (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h17 g) T) hQ) hy
  have h27 : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * wtLE p dep K 1 e ⊔ J * wtLE
      p dep K 1 e := by
    rw [h27]; exact sub_mem hSn (Submodule.mem_sup_right tendstoAtTop)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end ExplicitBounds2.SubspaceTheorem2
