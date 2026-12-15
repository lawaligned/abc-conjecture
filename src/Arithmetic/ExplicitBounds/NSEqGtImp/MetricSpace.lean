import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes

noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.ModP

private def memTheoremFinset (I : Finset CoordIdx) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))) (ω : Omega) :
    Omega :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem memTheorem_eq6 {I : Finset CoordIdx} {t : (n : I) → Fin (Alphabet.size (n : CoordIdx))}
    {ω : Omega} (h : coordsOn I ω = t) : memTheoremFinset I t ω = ω := by
  subst h
  funext n
  unfold memTheoremFinset
  split_ifs <;> rfl

private theorem dependsOn_eq_gt_memTheorem {Γ : Type} {E : Omega → Γ} {I K : Finset CoordIdx}
    (hE : DependsOn E ((I ∪ K : Finset CoordIdx) : Set CoordIdx))
    (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))) :
    DependsOn (fun ω => E (memTheoremFinset I t ω)) (K : Set CoordIdx) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold memTheoremFinset
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem zero_lt_prOf_eq (I : Finset CoordIdx) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))) :
    0 < prOf (fun ω => coordsOn I ω = t) :=
  NSImpFinSize.zero_lt_prOf ((NSImpFinSize.loc_coordsOn I).comp (· = t)) (ω := extend2 I t)
    (NSImpFinSize.coordsOn_extend2_eq I t)

theorem omegaImp3 : OmegaImpFinset := by
  intro Γ E I K K' g h6 h8 x2 hex hind
  classical
  have hIK : Disjoint I K := h6.mono_right Finset.subset_union_left
  have h9 : permute g (coordsOn I) = coordsOn I :=
    Renaming.permute_eq4 (ExistsImpPerm.renaming hex).1 h6.symm (NSImpFinSize.dependsOn_coordsOn_set_coordIdx I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))),
      DependsOn (fun ω => E (memTheoremFinset I t ω) = b) (K : Set CoordIdx) := fun b t =>
    NSImpFinSize.dependsOn (dependsOn_eq_gt_memTheorem x2 t)
      (NSImpFinSize.factorsThru _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))),
      DependsOn (permute g fun ω => E (memTheoremFinset I t ω) = a) (K' : Set CoordIdx) := fun a t => by
    simpa using ExistsImpPerm.dependsOn_permute_union_finset hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (memTheoremFinset I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (Alphabet.size (n : CoordIdx)),
      DependsOn (fun ω => coordsOn I ω = t) (I : Set CoordIdx) := fun t =>
    NSImpFinSize.dependsOn (NSImpFinSize.dependsOn_coordsOn_set_coordIdx I)
      (NSImpFinSize.factorsThru _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))),
      prOf (fun ω => E (memTheoremFinset I t ω) = b) = prOf (fun ω => E ω = b) := fun b t => by
    have h : prOf (fun ω => E ω = b ∧ coordsOn I ω = t) =
        prOf (fun ω => coordsOn I ω = t) * prOf (fun ω => E (memTheoremFinset I t ω) = b) := by
      rw [← NSImpFinSize.prOf_eq_gt_and (hT t) (hB b t) hIK]
      exact NSImpFinSize.prOf_eq_prOf2 fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [memTheorem_eq6 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [memTheorem_eq6 x] at e, x⟩⟩
    exact mul_left_cancel₀ (zero_lt_prOf_eq I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (Alphabet.size (n : CoordIdx))),
      prOf (fun ω => coordsOn I ω = t ∧ (permute g E ω = a ∧ E ω = b)) =
        prOf (fun ω => coordsOn I ω = t) * (prOf (fun ω => E ω = a) * prOf (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (memTheoremFinset I t ω) = b ∧
        permute g (fun ω => E (memTheoremFinset I t ω) = a) ω) ((K ∪ K' : Finset CoordIdx) : Set CoordIdx) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have h10 : prOf (fun ω => coordsOn I ω = t ∧ (permute g E ω = a ∧ E ω = b)) =
        prOf (fun ω => coordsOn I ω = t ∧
          (E (memTheoremFinset I t ω) = b ∧ permute g (fun ω => E (memTheoremFinset I t ω) = a) ω)) := by
      refine NSImpFinSize.prOf_eq_prOf2 fun ω => and_congr_right fun x => ?_
      have x' : coordsOn I (g.1.symm ω) = t := (congrFun h9 ω).trans x
      have hg : (permute g E ω = a) ↔ permute g (fun ω => E (memTheoremFinset I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (memTheoremFinset I t (g.1.symm ω)) = a
        rw [memTheorem_eq6 x']
      rw [hg, memTheorem_eq6 x, and_comm]
    rw [h10, NSImpFinSize.prOf_eq_gt_and (hT t) hKK' h6,
      NSImpFinSize.prOf_eq_gt_and (hB b t) (hgB a t) h8.symm,
      prOf_permute_eq_prOf g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (prOf fun ω => E ω = b)]
  have fn202 : ∀ a b : Γ, prOf (fun ω => permute g E ω = a ∧ E ω = b) =
      prOf (fun ω => E ω = a) * prOf (fun ω => E ω = b) := fun a b => by
    have h11 : Loc (fun ω => permute g E ω = a ∧ E ω = b) :=
      ((hind.1.permute g).paired hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← NSImpFinSize.sum_mem_prOf_eq_gt_eq_and (NSImpFinSize.loc_coordsOn I) h11 (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      NSImpFinSize.sum_mem_prOf_eq_eq (NSImpFinSize.loc_coordsOn I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, prOf (fun ω => permute g E ω = a) = prOf (fun ω => E ω = a) := fun a =>
    prOf_permute_eq_prOf g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.permute g, hind.1, fun a b => by rw [fn202, law]⟩,
    (hind.1.permute g).paired hind.1, NSImpFinSize.loc_coordsOn I, fun ⟨a, b⟩ t => ?_⟩
  have h14 : prOf (fun ω => paired (permute g E) E ω = (a, b) ∧ coordsOn I ω = t) =
      prOf (fun ω => coordsOn I ω = t ∧ (permute g E ω = a ∧ E ω = b)) :=
    NSImpFinSize.prOf_eq_prOf2 fun ω => by rw [Prod.ext_iff, and_comm]
  have h15 : prOf (fun ω => paired (permute g E) E ω = (a, b)) =
      prOf (fun ω => permute g E ω = a ∧ E ω = b) :=
    NSImpFinSize.prOf_eq_prOf2 fun ω => Prod.ext_iff
  rw [h14, h15, triple, fn202, mul_comm]

theorem metricSpace2 : MetricSpaceMulActionRenamingGroup := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : EqGt (permute g E) (permute g' E) := fun c =>
    (NSImpFinSize.eqGt_permute h1.2.1 g c).trans (NSImpFinSize.eqGt_permute h1.2.1 g' c).symm
  obtain ⟨γ, hγ, x2⟩ := NSImpFinSize.permute_eq_and_permute_eq (h1.1.paired h1.2.1) (h2.1.paired h2.2.1)
    (NSImpFinSize.eqGt_paired h1 h2 law fun _ => rfl)
  have hk : permute (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have h6 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ x2, h6]

end ExplicitBounds2.NSEqGtImp
