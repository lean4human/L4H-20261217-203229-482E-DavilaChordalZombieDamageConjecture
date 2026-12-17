-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.Elimination

/- The graph and two-round strategy are adapted from the Apache-2.0 Trureturing
   source D5/S3/Combinatorics/Graph/Chordal/DavilaDamageRefutation.lean at the
   revision above. The proof uses the game and domination definitions in Target.lean. -/

open D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
  (Move PursuitRule Position CopStrategy RobberStrategy play damaged CanBound
    canBound_card damageNumber zombie zdmg)

variable {V : Type*} {G : SimpleGraph V}

private theorem davila482eMemDamaged [Fintype V] {P : PursuitRule V} {G : SimpleGraph V}
    {C : CopStrategy P} {R : RobberStrategy G} {v : V} :
    v ∈ damaged C R ↔
      ∃ n p q, play C R n = some p ∧ play C R (n + 1) = some q ∧ p.1.robber = v := by
  classical
  simp [damaged]

private theorem davila482eCanBoundOfDamageNumberLe [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (P : PursuitRule V) (k : ℕ) (h : damageNumber G P ≤ k) : CanBound G P k := by
  classical
  let existsBound : ∃ n, CanBound G P n :=
    ⟨_, canBound_card G P (Classical.choice ‹Nonempty V›)⟩
  obtain ⟨C, hC⟩ := Nat.find_spec existsBound
  exact ⟨C, fun R => (hC R).trans h⟩

private theorem davila482ePlaySuccOfSurvives {P : PursuitRule V} {C : CopStrategy P}
    {R : RobberStrategy G} {n : ℕ} {p : Position V} {past : List (Position V)}
    (hs : play C R n = some (p, past)) (hc : (C.turn past p).val ≠ p.robber) :
    play C R (n + 1) =
      some (⟨(C.turn past p).val, (R.turn past p (C.turn past p).val).val⟩, p :: past) := by
  classical
  rw [play, hs]
  simp [hc]

/-- A safe initial position with a distinct and safe reply to each legal opening. -/
private def Davila482ETwoRoundEscape (G : SimpleGraph V) (c x : V) : Prop :=
  ¬ Move G c x ∧ ∀ d, Move G c d →
    ∃ y, x ≠ y ∧ Move G x y ∧ ¬ Move G d y

/-- The same history-dependent robber strategy works against every legal pursuer
strategy whose moves are ordinary moves. It moves on round one and passes thereafter. -/
private theorem davila482eExistsStrategyForTwo [Fintype V] (h : ∀ c, ∃ x, Davila482ETwoRoundEscape G c x)
    (P : PursuitRule V) (hP : ∀ c r d, P.legal c r d → Move G c d) :
    ∃ R : RobberStrategy G, ∀ C : CopStrategy P, 2 ≤ (damaged C R).card := by
  classical
  let x (c : V) : V := (h c).choose
  have hx (c : V) : Davila482ETwoRoundEscape G c (x c) := (h c).choose_spec
  let reply (c d : V) (hd : Move G c d) : V := ((hx c).2 d hd).choose
  have hr (c d : V) (hd : Move G c d) :
      x c ≠ reply c d hd ∧ Move G (x c) (reply c d hd) ∧ ¬ Move G d (reply c d hd) :=
    ((hx c).2 d hd).choose_spec
  let R : RobberStrategy G :=
    ⟨x, fun past p d =>
      if h₀ : past = [] ∧ p.robber = x p.pursuer ∧ Move G p.pursuer d then
        ⟨reply p.pursuer d h₀.2.2, Eq.mpr (congrArg (fun t => Move G t (reply p.pursuer d h₀.2.2)) h₀.2.1)
          (hr p.pursuer d h₀.2.2).2.1⟩
      else ⟨p.robber, Or.inl rfl⟩⟩
  refine ⟨R, fun C => ?_⟩
  let p : Position V := ⟨C.start, x C.start⟩
  have h₀ : play C R 0 = some (p, []) := rfl
  let d := (C.turn [] p).val
  have hd : Move G C.start d := hP _ _ _ (C.turn [] p).property
  have hdne : d ≠ p.robber := by
    intro heq
    apply (hx C.start).1
    change Move G C.start p.robber
    rw [← heq]
    exact hd
  let y := reply C.start d hd
  have hfirst : (R.turn [] p d).val = y := by
    change (if h₀ : ([] : List (Position V)) = [] ∧ p.robber = x p.pursuer ∧
        Move G p.pursuer d then _ else _ : {s // Move G p.robber s}).val = _
    rw [dite_eq_left ⟨rfl, rfl, hd⟩]
  let q : Position V := ⟨d, y⟩
  have h₁ : play C R 1 = some (q, [p]) := by
    have hs := davila482ePlaySuccOfSurvives h₀ hdne
    change play C R 1 = some (⟨d, (R.turn [] p d).val⟩, [p]) at hs
    rw [hfirst] at hs
    exact hs
  have he : (C.turn [p] q).val ≠ q.robber := by
    intro heq
    apply (hr C.start d hd).2.2
    change Move G q.pursuer q.robber
    rw [← heq]
    exact hP _ _ _ (C.turn [p] q).property
  have h₂ := davila482ePlaySuccOfSurvives h₁ he
  have hpMem : x C.start ∈ damaged C R := davila482eMemDamaged.mpr ⟨0, _, _, h₀, h₁, rfl⟩
  have hqMem : y ∈ damaged C R := davila482eMemDamaged.mpr ⟨1, _, _, h₁, h₂, rfl⟩
  have hsub : ({x C.start, y} : Finset V) ⊆ damaged C R := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hpMem
    · exact hqMem
  have hc := Finset.card_le_card hsub
  have hne : x C.start ≠ y := (hr C.start d hd).1
  rwa [Finset.card_pair hne] at hc

private theorem davila482eTwoLeDamageNumber [Fintype V] [Nonempty V] (h : ∀ c, ∃ x, Davila482ETwoRoundEscape G c x)
    (P : PursuitRule V) (hP : ∀ c r d, P.legal c r d → Move G c d) :
    2 ≤ damageNumber G P := by
  obtain ⟨R, hR⟩ := davila482eExistsStrategyForTwo h P hP
  obtain ⟨C, hC⟩ := davila482eCanBoundOfDamageNumberLe G P _ le_rfl
  exact (hR C).trans (hC R)

private abbrev Davila482EVertex := Fin 12

/-- The base triangle is 9, 10, 11. Vertices 0–5 are the y,z pairs in cyclic
edge order. Vertices 6–8 are the corresponding x vertices. -/
private def davila482eEdges : Finset (Sym2 Davila482EVertex) :=
  {s(9, 10), s(10, 11), s(11, 9),
   s(9, 6), s(10, 6), s(9, 0), s(6, 0), s(10, 1), s(6, 1),
   s(10, 7), s(11, 7), s(10, 2), s(7, 2), s(11, 3), s(7, 3),
   s(11, 8), s(9, 8), s(11, 4), s(8, 4), s(9, 5), s(8, 5)}

private def davila482eGraph : SimpleGraph Davila482EVertex :=
  SimpleGraph.fromEdgeSet (davila482eEdges : Set (Sym2 Davila482EVertex))

private instance : DecidableRel davila482eGraph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (davila482eEdges : Set (Sym2 Davila482EVertex))).Adj)

private instance (u v : Davila482EVertex) : Decidable (Move davila482eGraph u v) :=
  inferInstanceAs (Decidable (u = v ∨ davila482eGraph.Adj u v))

private def davila482eCore : Finset Davila482EVertex := {9, 10, 11}

private def davila482eX (i : Fin 3) : Davila482EVertex := ⟨i.val + 6, by omega⟩
private def davila482eY (i : Fin 3) : Davila482EVertex := ⟨2 * i.val, by omega⟩
private def davila482eZ (i : Fin 3) : Davila482EVertex := ⟨2 * i.val + 1, by omega⟩

private theorem davila482eCoreCover :
    ∀ v : Davila482EVertex, ∃ u ∈ davila482eCore, Move davila482eGraph u v := by
  decide

private theorem davila482eCoreClique :
    ∀ u v : Davila482EVertex,
      u ∈ davila482eCore → v ∈ davila482eCore → u ≠ v → davila482eGraph.Adj u v := by
  decide

private theorem davila482eReachableOfMove {u v : Davila482EVertex}
    (h : Move davila482eGraph u v) : davila482eGraph.Reachable u v :=
  h.elim (fun h => h ▸ SimpleGraph.Reachable.refl u) SimpleGraph.Adj.reachable

private theorem davila482eGraphConnected : davila482eGraph.Connected := by
  have fromCore (v : Davila482EVertex) : davila482eGraph.Reachable 9 v := by
    obtain ⟨u, hu, huv⟩ := davila482eCoreCover v
    by_cases he : (9 : Davila482EVertex) = u
    · subst u
      exact davila482eReachableOfMove huv
    · exact (davila482eCoreClique 9 u (by decide) hu he).reachable.trans
        (davila482eReachableOfMove huv)
  exact { preconnected := fun u v => (fromCore u).symm.trans (fromCore v)
          nonempty := ⟨9⟩ }

private theorem davila482eCoreConnected :
    (davila482eGraph.induce (davila482eCore : Set Davila482EVertex)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨9, by decide⟩⟩ }
  intro u v
  by_cases h : u = v
  · exact h ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable
      (davila482eCoreClique _ _ u.property v.property (fun e => h (Subtype.ext e)))

private theorem davila482eDisjointY :
    ∀ u : Davila482EVertex, ∀ i j : Fin 3, i ≠ j →
      Move davila482eGraph u (davila482eY i) → ¬ Move davila482eGraph u (davila482eY j) := by
  decide

private theorem davila482eDominationLower {S : Finset Davila482EVertex}
    (h : ∀ v, ∃ u ∈ S, Move davila482eGraph u v) : 3 ≤ S.card := by
  classical
  let f (i : Fin 3) : S := ⟨(h (davila482eY i)).choose, (h (davila482eY i)).choose_spec.1⟩
  have hf (i : Fin 3) : Move davila482eGraph (f i).val (davila482eY i) :=
    (h (davila482eY i)).choose_spec.2
  have hInj : Function.Injective f := by
    intro i j e
    by_contra hn
    exact davila482eDisjointY (f i).val i j hn (hf i) (e.symm ▸ hf j)
  simpa using Fintype.card_le_of_injective f hInj

private theorem davila482eGammaC : gammaC davila482eGraph davila482eGraphConnected = 3 := by
  classical
  let admissible (k : ℕ) : Prop :=
    ∃ S : Finset Davila482EVertex,
      ((∀ v, ∃ u ∈ S, Move davila482eGraph u v) ∧
        (davila482eGraph.induce (S : Set Davila482EVertex)).Connected) ∧ S.card = k
  have coreWitness : admissible 3 :=
    ⟨davila482eCore, ⟨davila482eCoreCover, davila482eCoreConnected⟩, by decide⟩
  have existsWitness : ∃ k, admissible k := ⟨3, coreWitness⟩
  change Nat.find existsWitness = 3
  apply Nat.le_antisymm
  · exact Nat.find_min' existsWitness coreWitness
  · obtain ⟨S, ⟨hS, _⟩, hcard⟩ := Nat.find_spec existsWitness
    rw [← hcard]
    exact davila482eDominationLower hS

/-- Each later neighbor occurs in this pair. A repeated vertex is sufficient
when there is at most one later neighbor. -/
private def davila482eLaterPair : Davila482EVertex → Davila482EVertex × Davila482EVertex :=
  ![(6, 9), (6, 10), (7, 10), (7, 11), (8, 11), (8, 9),
    (9, 10), (10, 11), (9, 11), (10, 11), (11, 11), (11, 11)]

private theorem davila482eLaterNeighbor :
    ∀ v u : Davila482EVertex, v.val < u.val → davila482eGraph.Adj v u →
      u = (davila482eLaterPair v).1 ∨ u = (davila482eLaterPair v).2 := by
  intro v
  fin_cases v <;> decide

private theorem davila482eLaterPairAdj :
    ∀ v : Davila482EVertex, (davila482eLaterPair v).1 ≠ (davila482eLaterPair v).2 →
      davila482eGraph.Adj (davila482eLaterPair v).1 (davila482eLaterPair v).2 := by
  decide

private theorem davila482eEliminationOrder : davila482eGraph.IsPEO Fin.val := by
  refine ⟨Fin.val_injective, fun v u hu w hw hn => ?_⟩
  rcases davila482eLaterNeighbor v u hu.1 hu.2 with rfl | rfl <;>
    rcases davila482eLaterNeighbor v w hw.1 hw.2 with rfl | rfl
  · exact (hn rfl).elim
  · exact davila482eLaterPairAdj v hn
  · exact (davila482eLaterPairAdj v hn.symm).symm
  · exact (hn rfl).elim

private theorem davila482eGraphChordal : davilaChordal davila482eGraph := by
  change davila482eGraph.IsChordal
  exact SimpleGraph.PinnedElimination.isChordal_of_isPEO davila482eEliminationOrder

private theorem davila482eSafeX :
    ∀ c : Davila482EVertex, ∃ i : Fin 3, ¬ Move davila482eGraph c (davila482eX i) := by
  decide

private theorem davila482eGadgetExits :
    ∀ i : Fin 3,
      (davila482eX i ≠ davila482eY i ∧ davila482eGraph.Adj (davila482eX i) (davila482eY i)) ∧
      (davila482eX i ≠ davila482eZ i ∧ davila482eGraph.Adj (davila482eX i) (davila482eZ i)) := by
  decide

private theorem davila482eOnlyXBlocksBoth :
    ∀ i : Fin 3, ∀ d : Davila482EVertex,
      Move davila482eGraph d (davila482eY i) → Move davila482eGraph d (davila482eZ i) →
        d = davila482eX i := by
  decide

private theorem davila482eGraphEscape : ∀ c, ∃ r, Davila482ETwoRoundEscape davila482eGraph c r := by
  intro c
  obtain ⟨i, hi⟩ := davila482eSafeX c
  refine ⟨davila482eX i, hi, fun d hd => ?_⟩
  classical
  by_cases hy : Move davila482eGraph d (davila482eY i)
  · refine ⟨davila482eZ i, (davila482eGadgetExits i).2.1,
      Or.inr (davila482eGadgetExits i).2.2, fun hz => ?_⟩
    exact hi ((davila482eOnlyXBlocksBoth i d hy hz) ▸ hd)
  · exact ⟨davila482eY i, (davila482eGadgetExits i).1.1,
      Or.inr (davila482eGadgetExits i).1.2, hy⟩

private theorem davila482eZombieDamage : 2 ≤ zdmg davila482eGraph davila482eGraphConnected := by
  change 2 ≤ damageNumber davila482eGraph (zombie davila482eGraph davila482eGraphConnected)
  refine davila482eTwoLeDamageNumber davila482eGraphEscape _ ?_
  intro c r d hmove
  change (c = r ∧ d = r) ∨
    (c ≠ r ∧ davila482eGraph.Adj c d ∧ davila482eGraph.dist d r = davila482eGraph.dist c r - 1) at hmove
  rcases hmove with ⟨heq, rfl⟩ | ⟨_, hadj, _⟩
  · exact Or.inl heq
  · exact Or.inr hadj

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  change davilaChordalBound ∧ davilaChordalSharpness at h
  have universalBound := h.1
  unfold davilaChordalBound at universalBound
  have upper := (universalBound Davila482EVertex davila482eGraph
    davila482eGraphConnected davila482eGraphChordal).2
  rw [davila482eGammaC] at upper
  have lower := davila482eZombieDamage
  omega
