import Mathlib

variable {V : Type*}

def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Move
    (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A rule specifies legal pursuer moves and supplies one at every position. -/
structure D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule (V : Type*) where
  legal : V → V → V → Prop
  total : ∀ c r, ∃ d, legal c r d

def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.ordinary (G : SimpleGraph V) :
    D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V where
  legal c _ d := D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Move G c d
  total c _ := ⟨c, Or.inl rfl⟩

/-- At coincidence the capture is immediate. At distinct vertices the zombie must
take an edge that decreases the distance by one. -/
def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.zombie
    (G : SimpleGraph V) (hG : G.Connected) :
    D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V where
  legal c r d :=
    (c = r ∧ d = r) ∨ (c ≠ r ∧ G.Adj c d ∧ G.dist d r = G.dist c r - 1)
  total c r := by
    by_cases h : c = r
    · exact ⟨r, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨p, hp⟩ := (hG c r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (h rfl).elim
    | cons e q =>
      refine ⟨_, Or.inr ⟨h, e, ?_⟩⟩
      have hq := G.dist_le q
      have ht := e.reachable.dist_triangle_left r
      have he : G.dist _ _ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

structure D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position (V : Type*) where
  pursuer : V
  robber : V

/-- Previous round starts in reverse order, followed separately by the current
position. Consecutive positions record both moves of each completed round. -/
structure D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CopStrategy
    (P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V) where
  start : V
  turn : List (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V) →
    (p : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V) →
    {d // P.legal p.pursuer p.robber d}

structure D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.RobberStrategy (G : SimpleGraph V) where
  start : V → V
  turn : List (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V) →
    (p : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V) → V →
    {s // D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Move G p.robber s}

abbrev D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.History (V : Type*) :=
  D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V ×
    List (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.Position V)

/-- A captured play stays terminal. A successful round appends the previous
position to the history only after the robber completes a legal move. -/
noncomputable def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.play
    {P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V} {G : SimpleGraph V}
    (C : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CopStrategy P)
    (R : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.RobberStrategy G) :
    ℕ → Option (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.History V)
  | 0 => some (⟨C.start, R.start C.start⟩, [])
  | n + 1 => by
    classical
    exact (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.play C R n).bind fun (p, past) =>
      let d := (C.turn past p).val
      if d = p.robber then none
      else some (⟨d, (R.turn past p d).val⟩, p :: past)

/-- All scored departure vertices on the play, including plays of infinite duration. -/
noncomputable def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.damaged [Fintype V]
    {P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V} {G : SimpleGraph V}
    (C : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CopStrategy P)
    (R : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.RobberStrategy G) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ n p q, D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.play C R n = some p ∧
      D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.play C R (n + 1) = some q ∧ p.1.robber = v

def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CanBound [Fintype V]
    (G : SimpleGraph V) (P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V) (k : ℕ) : Prop :=
  ∃ C : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CopStrategy P,
    ∀ R : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.RobberStrategy G,
      (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.damaged C R).card ≤ k

theorem D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.canBound_card [Fintype V]
    (G : SimpleGraph V) (P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V) (v : V) :
    D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.CanBound G P (Fintype.card V) := by
  classical
  refine ⟨⟨v, fun _ p => ⟨(P.total p.pursuer p.robber).choose,
    (P.total p.pursuer p.robber).choose_spec⟩⟩, fun R => ?_⟩
  exact Finset.card_le_univ _

/-- The least uniform bound that a pursuer strategy can guarantee. -/
noncomputable def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.damageNumber [Fintype V]
    (G : SimpleGraph V) (P : D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.PursuitRule V)
    [Nonempty V] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card V,
    D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.canBound_card G P (Classical.choice ‹Nonempty V›)⟩

noncomputable def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.dmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ℕ :=
  D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.damageNumber G
    (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.ordinary G)

noncomputable def D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.zdmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) : ℕ :=
  D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.damageNumber G
    (D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation.zombie G hG)

/-! Davila's chordal damage conjecture

Source is arXiv:2607.16382v1, §7, pp. 12–13. The damage games above are
reused from the Conjecture 22 request. The chordality and domination
definitions follow the pinned Trureturing development.
-/

open D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation (Move dmg zdmg)

/-- Every cycle of length at least four has a chord. -/
def davilaChordal (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
    ∃ x y : V, x ∈ c.support ∧ y ∈ c.support ∧ G.Adj x y ∧ s(x, y) ∉ c.edges

private def Dominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ u ∈ S, Move G u v

private def ConnectedDominates (G : SimpleGraph V) (S : Finset V) : Prop :=
  Dominates G S ∧ (G.induce (S : Set V)).Connected

private theorem exists_connectedDominates [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ k, ∃ S : Finset V, ConnectedDominates G S ∧ S.card = k := by
  classical
  refine ⟨Fintype.card V, Finset.univ, ⟨fun v => ⟨v, Finset.mem_univ _, Or.inl rfl⟩, ?_⟩,
    Finset.card_univ⟩
  rw [Finset.coe_univ]
  exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG

noncomputable def gammaC [Fintype V] (G : SimpleGraph V) (hG : G.Connected) : ℕ := by
  classical
  exact Nat.find (exists_connectedDominates hG)

/-- The universal equality and connected-domination upper bound. -/
def davilaChordalBound : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.Connected),
    davilaChordal G → dmg G = zdmg G hG ∧ zdmg G hG ≤ gammaC G hG / 2

/-- A chordal graph of positive connected domination attains the coefficient one half.
Even-order paths with at least four vertices give examples in the paper. -/
def davilaChordalSharpness : Prop :=
  ∃ (V : Type) (finite : Fintype V) (nonempty : Nonempty V)
    (G : SimpleGraph V) (hG : G.Connected),
    letI : Fintype V := finite
    letI : Nonempty V := nonempty
    davilaChordal G ∧ 0 < gammaC G hG ∧ dmg G = zdmg G hG ∧
      2 * zdmg G hG = gammaC G hG

/-- Conjecture 21, including the davilaChordalSharpness assertion explained immediately after it. -/
def wishpool_target_prop : Prop :=
  davilaChordalBound ∧ davilaChordalSharpness
