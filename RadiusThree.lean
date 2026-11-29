import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.ByContra

/-!
Partial formalization of Alex Chen's radius-three tree manuscript.

This file checks the neighborhood-shattering obstruction in Section 3,
several finite coloring and selection lemmas from Section 5, and the
finite packing argument in Section 6 under its two stated coloring bounds.
The paper's probabilistic bounds and its full rich-neighborhood theorem are
outside the scope of this file.
-/

namespace RadiusThree

section PrivateIndices

variable {a : ℕ}

/-- Two consecutive lists move in the prescribed direction in each coordinate. -/
def ListMoves (inc : Fin a → Prop) (f g : Fin a → ℕ) : Prop :=
  ∀ j, (inc j → f j < g j) ∧ (¬ inc j → g j < f j)

theorem ListMoves.trans {inc : Fin a → Prop} {f g h : Fin a → ℕ}
    (hfg : ListMoves inc f g) (hgh : ListMoves inc g h) :
    ListMoves inc f h := by
  intro j
  exact ⟨fun hj => (hfg j).1 hj |>.trans ((hgh j).1 hj),
    fun hj => (hgh j).2 hj |>.trans ((hfg j).2 hj)⟩

/-- An entry shared by two strictly sorted lists cannot change
from an increasing coordinate to a decreasing coordinate, or conversely. -/
theorem common_entry_same_direction {inc : Fin a → Prop} {f g : Fin a → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hm : ListMoves inc f g)
    {j l : Fin a} (he : f j = g l) : inc j ↔ inc l := by
  classical
  rcases lt_trichotomy l j with hlt | heq | hgt
  · have hl : f l < g l := (hf hlt).trans_eq he
    have hj : f j < g j := he.trans_lt (hg hlt)
    have hir : inc j := by
      by_contra hn
      exact (not_lt_of_ge hj.le) ((hm j).2 hn)
    have hil : inc l := by
      by_contra hn
      exact (not_lt_of_ge hl.le) ((hm l).2 hn)
    exact iff_of_true hir hil
  · subst l
    exact Iff.rfl
  · have hj : g j < f j := (hg hgt).trans_eq he.symm
    have hl : g l < f l := he.symm.trans_lt (hf hgt)
    have hnj : ¬inc j := fun hi => (not_lt_of_ge hj.le) ((hm j).1 hi)
    have hnl : ¬inc l := fun hi => (not_lt_of_ge hl.le) ((hm l).1 hi)
    exact iff_of_false hnj hnl

/-- The first increasing entry of an earlier list is private against a later list. -/
theorem first_increasing_private {inc : Fin a → Prop} {f g : Fin a → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hm : ListMoves inc f g)
    {j : Fin a} (hj : inc j) (hfirst : ∀ l, inc l → j ≤ l) :
    ∀ l, f j ≠ g l := by
  intro l he
  have hil := (common_entry_same_direction hf hg hm he).mp hj
  have hlt := ((hm j).1 hj).trans_le (hg.monotone (hfirst l hil))
  exact (ne_of_lt hlt) he

/-- The last increasing entry of a later list is private against an earlier list. -/
theorem last_increasing_private {inc : Fin a → Prop} {f g : Fin a → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hm : ListMoves inc f g)
    {j : Fin a} (hj : inc j) (hlast : ∀ l, inc l → l ≤ j) :
    ∀ l, g j ≠ f l := by
  intro l he
  have hil := (common_entry_same_direction hf hg hm he.symm).mpr hj
  have hlt := (hf.monotone (hlast l hil)).trans_lt ((hm j).1 hj)
  exact (ne_of_lt hlt) he.symm

/-- The four applications of the private-index argument on one path. -/
theorem four_private_indices {inc : Fin a → Prop} {f₀ f₁ f₂ f₃ : Fin a → ℕ}
    (hs₀ : StrictMono f₀) (hs₁ : StrictMono f₁) (hs₂ : StrictMono f₂)
    (hs₃ : StrictMono f₃) (h₀₁ : ListMoves inc f₀ f₁)
    (h₁₂ : ListMoves inc f₁ f₂) (h₂₃ : ListMoves inc f₂ f₃)
    {first last : Fin a} (hfi : inc first) (hla : inc last)
    (hfirst : ∀ l, inc l → first ≤ l) (hlast : ∀ l, inc l → l ≤ last) :
    (∀ l, f₀ first ≠ f₁ l ∧ f₀ first ≠ f₂ l) ∧
    (∀ l, f₁ first ≠ f₂ l ∧ f₁ first ≠ f₃ l) ∧
    (∀ l, f₂ last ≠ f₁ l ∧ f₂ last ≠ f₀ l) ∧
    (∀ l, f₃ last ≠ f₂ l ∧ f₃ last ≠ f₁ l) := by
  exact ⟨fun l => ⟨first_increasing_private hs₀ hs₁ h₀₁ hfi hfirst l,
      first_increasing_private hs₀ hs₂ (h₀₁.trans h₁₂) hfi hfirst l⟩,
    fun l => ⟨first_increasing_private hs₁ hs₂ h₁₂ hfi hfirst l,
      first_increasing_private hs₁ hs₃ (h₁₂.trans h₂₃) hfi hfirst l⟩,
    fun l => ⟨last_increasing_private hs₁ hs₂ h₁₂ hla hlast l,
      last_increasing_private hs₀ hs₂ (h₀₁.trans h₁₂) hla hlast l⟩,
    fun l => ⟨last_increasing_private hs₂ hs₃ h₂₃ hla hlast l,
      last_increasing_private hs₁ hs₃ (h₁₂.trans h₂₃) hla hlast l⟩⟩

end PrivateIndices

section Orientations

variable {V : Type*}

/-- Without a three-edge directed walk, the maximum predecessor depth
is a proper three-coloring of the underlying edge relation. -/
theorem color_three_of_no_walk (step : V → V → Prop)
    (hw : ¬ ∃ v₀ v₁ v₂ v₃, step v₀ v₁ ∧ step v₁ v₂ ∧ step v₂ v₃) :
    ∃ c : V → Fin 3, ∀ x y, step x y → c x ≠ c y := by
  classical
  let incoming (v : V) : Prop := ∃ u, step u v
  let twoSteps (v : V) : Prop := ∃ u w, step u w ∧ step w v
  let c (v : V) : Fin 3 := if twoSteps v then 2 else if incoming v then 1 else 0
  refine ⟨c, ?_⟩
  intro x y hxy
  have hinY : incoming y := ⟨x, hxy⟩
  have hnoX : ¬twoSteps x := by
    rintro ⟨u, w, huw, hwx⟩
    exact hw ⟨u, w, x, y, huw, hwx, hxy⟩
  by_cases hinX : incoming x
  · obtain ⟨u, hux⟩ := hinX
    have htY : twoSteps y := ⟨u, x, hux, hxy⟩
    simp [c, hnoX, show incoming x from ⟨u, hux⟩, htY]
  · have hnoY : ¬twoSteps y ∨ twoSteps y := em _ |>.symm
    rcases hnoY with h | h <;> simp [c, hnoX, hinX, hinY, h]

/-- A sign pattern fixes the direction of motion of all but the
first coordinate, which always increases. -/
def signStep {a : ℕ} (adj : V → V → Prop) (sig : V → Fin (a + 1) → ℕ)
    (p : Fin a → Bool) (x y : V) : Prop :=
  adj x y ∧ sig x 0 < sig y 0 ∧
    ∀ j : Fin a, if p j then sig x j.succ < sig y j.succ
      else sig y j.succ < sig x j.succ

theorem adjacent_has_sign {a : ℕ} {adj : V → V → Prop}
    {sig : V → Fin (a + 1) → ℕ}
    (hcoords : ∀ x y, adj x y → ∀ i, sig x i ≠ sig y i)
    {x y : V} (hxy : adj x y) (h₀ : sig x 0 < sig y 0) :
    ∃ p, signStep adj sig p x y := by
  refine ⟨fun j => decide (sig x j.succ < sig y j.succ), hxy, h₀, ?_⟩
  intro j
  by_cases h : sig x j.succ < sig y j.succ
  · simp [h]
  · have h' : sig y j.succ < sig x j.succ :=
      lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm (hcoords x y hxy j.succ))
    simp [h, h']

/-- The product-coloring step of the eligible-path proof.
The alternative on the right provides a path in one sign orientation. -/
theorem color_or_monotone_path {a : ℕ} (adj : V → V → Prop)
    (sig : V → Fin (a + 1) → ℕ) (hsym : Symmetric adj)
    (hcoords : ∀ x y, adj x y → ∀ i, sig x i ≠ sig y i) :
    (∃ c : V → ((Fin a → Bool) → Fin 3), ∀ x y, adj x y → c x ≠ c y) ∨
    ∃ (p : Fin a → Bool) (x₀ x₁ x₂ x₃ : V),
      signStep adj sig p x₀ x₁ ∧ signStep adj sig p x₁ x₂ ∧
      signStep adj sig p x₂ x₃ := by
  classical
  by_cases h : ∃ (p : Fin a → Bool) (x₀ x₁ x₂ x₃ : V),
      signStep adj sig p x₀ x₁ ∧ signStep adj sig p x₁ x₂ ∧
      signStep adj sig p x₂ x₃
  · exact Or.inr h
  · left
    have hc (p : Fin a → Bool) :
        ∃ c : V → Fin 3, ∀ x y, signStep adj sig p x y → c x ≠ c y :=
      color_three_of_no_walk (signStep adj sig p) (by
        rintro ⟨x₀, x₁, x₂, x₃, hpath⟩
        exact h ⟨p, x₀, x₁, x₂, x₃, hpath⟩)
    refine ⟨fun x p => (hc p).choose x, ?_⟩
    intro x y hxy he
    have hcompare := lt_or_gt_of_ne (hcoords x y hxy 0)
    rcases hcompare with h₀ | h₀
    · obtain ⟨p, hp⟩ := adjacent_has_sign hcoords hxy h₀
      exact (hc p).choose_spec x y hp (congrFun he p)
    · obtain ⟨p, hp⟩ := adjacent_has_sign hcoords (hsym hxy) h₀
      exact (hc p).choose_spec y x hp (congrFun he.symm p)

theorem sign_palette_card (a : ℕ) :
    Fintype.card ((Fin a → Bool) → Fin 3) = 3 ^ (2 ^ a) := by
  simp [Fintype.card_fun]

end Orientations

section Conflicts

variable {V : Type*}

/-- The graph on labels used in the packing arguments has an edge
whenever either direction sends a conflict. Loops are ignored. -/
def Conflict (arc : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ (arc x y ∨ arc y x)

instance [DecidableEq V] (arc : V → V → Prop) [DecidableRel arc] :
    DecidableRel (Conflict arc) := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (arc x y ∨ arc y x)))

/-- An explicit proper palette on a finite induced vertex set. -/
def ColorableOn (adj : V → V → Prop) (U : Finset V) (n : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ U, c x < n) ∧ ∀ x ∈ U, ∀ y ∈ U, adj x y → c x ≠ c y

private theorem sum_indicator (U : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ x ∈ U, if p x then (1 : ℕ) else 0) = (U.filter p).card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    by_cases hp : p x <;> simp [Finset.sum_insert hx, Finset.filter_insert, hp, ih, hx,
      Nat.add_comm]

private theorem low_conflict_degree [DecidableEq V] (U : Finset V)
    (arc : V → V → Prop) [DecidableRel arc] (b : ℕ) (hne : U.Nonempty)
    (hout : ∀ x ∈ U, (U.filter (fun y => x ≠ y ∧ arc x y)).card ≤ b) :
    ∃ x ∈ U, (U.filter (Conflict arc x)).card ≤ 2 * b := by
  classical
  let count (x y : V) : ℕ := if x ≠ y ∧ arc x y then 1 else 0
  let deg (x : V) : ℕ := (U.filter (Conflict arc x)).card
  have heq (x : V) : (∑ y ∈ U, count x y) = (U.filter (fun y => x ≠ y ∧ arc x y)).card :=
    sum_indicator U (fun y => x ≠ y ∧ arc x y)
  have hdegree (x : V) :
      deg x ≤ (∑ y ∈ U, count x y) + (∑ y ∈ U, count y x) := by
    change (U.filter (Conflict arc x)).card ≤ _
    rw [← sum_indicator U (Conflict arc x), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases hxy : x = y
    · subst y
      simp [Conflict, count]
    · have hyx : y ≠ x := Ne.symm hxy
      by_cases h₁ : arc x y <;> by_cases h₂ : arc y x <;>
        simp [Conflict, count, hxy, hyx, h₁, h₂]
  have hs : (∑ x ∈ U, ∑ y ∈ U, count x y) ≤ U.card * b := by
    calc
      _ ≤ ∑ _x ∈ U, b :=
        Finset.sum_le_sum (fun x hx => by rw [heq x]; exact hout x hx)
      _ = _ := by simp
  have htotal : (∑ x ∈ U, deg x) ≤ 2 * (U.card * b) := by
    calc
      _ ≤ ∑ x ∈ U, ((∑ y ∈ U, count x y) + (∑ y ∈ U, count y x)) :=
        Finset.sum_le_sum (fun x _ => hdegree x)
      _ = (∑ x ∈ U, ∑ y ∈ U, count x y) * 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun x y => count y x)]
        omega
      _ ≤ _ := by omega
  by_contra! hbad
  have hsize : 0 < U.card := Finset.card_pos.mpr hne
  have hlower : U.card * (2 * b + 1) ≤ ∑ x ∈ U, deg x := by
    calc
      _ = ∑ _x ∈ U, (2 * b + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => Nat.succ_le_of_lt (hbad x hx)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm U.card 2,
    Nat.mul_assoc] at hlower
  omega

/-- Greedy coloring of a finite graph that always has a low-degree vertex. -/
theorem color_of_degeneracy [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (hsym : Symmetric adj) (hloop : Irreflexive adj)
    (U : Finset V) (q : ℕ)
    (hlow : ∀ S ⊆ U, S.Nonempty → ∃ x ∈ S, (S.filter (adj x)).card ≤ q) :
    ColorableOn adj U (q + 1) := by
  classical
  revert hlow
  refine Finset.strongInductionOn U ?_
  intro S ih hlow
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx, hdegree⟩ := hlow S (Finset.Subset.refl _) hne
    let rest := S.erase x
    have hrest : rest ⊆ S := Finset.erase_subset _ _
    have hlt : rest ⊂ S := Finset.erase_ssubset hx
    obtain ⟨c, hb, hp⟩ := ih rest hlt (fun T hT hneT => hlow T (hT.trans hrest) hneT)
    let used := (S.filter (adj x)).image c
    have hu : used.card ≤ q := Finset.card_image_le.trans hdegree
    have hcards : used.card < (Finset.range (q + 1)).card := by
      rw [Finset.card_range]
      omega
    obtain ⟨col, hcol, hfresh⟩ := Finset.exists_mem_not_mem_of_card_lt_card hcards
    let c' (y : V) := if y = x then col else c y
    refine ⟨c', ?_, ?_⟩
    · intro y hy
      by_cases hyx : y = x
      · simpa [c', hyx] using Finset.mem_range.mp hcol
      · simpa [c', hyx] using hb y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    · intro u hu v hv huv he
      by_cases hux : u = x
      · subst u
        have hvx : v ≠ x := fun heq => hloop x (heq ▸ huv)
        have he' : col = c v := by simpa [c', hvx] using he
        apply hfresh
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, he'.symm⟩
      · by_cases hvx : v = x
        · subst v
          have he' : c u = col := by simpa [c', hux] using he
          apply hfresh
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hsym huv⟩, he'⟩
        · exact hp u (Finset.mem_erase.mpr ⟨hux, hu⟩)
            v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv
            (by simpa [c', hux, hvx] using he)
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    exact ⟨fun _ => 0, by simp, by simp⟩

/-- The edge-charging coloring bound used for projected conflicts. -/
theorem color_conflicts [DecidableEq V] (U : Finset V)
    (arc : V → V → Prop) [DecidableRel arc] (b : ℕ)
    (hout : ∀ x ∈ U, (U.filter (fun y => x ≠ y ∧ arc x y)).card ≤ b) :
    ColorableOn (Conflict arc) U (2 * b + 1) := by
  refine color_of_degeneracy (Conflict arc) (fun {_ _} h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ h => h.1 rfl) U (2 * b) ?_
  intro S hS hne
  refine low_conflict_degree S arc b hne ?_
  intro x hx
  apply (Finset.card_le_card ?_).trans (hout x (hS hx))
  intro y hy
  have hh := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hS hh.1, hh.2⟩

/-- A directed conflict system with at most \(b\) outgoing conflicts
per index has \(k\) mutually compatible indices among
\((k-1)(2b+1)+1\) candidates. -/
theorem select_compatible [DecidableEq V] (U : Finset V)
    (arc : V → V → Prop) [DecidableRel arc] (b k : ℕ)
    (hout : ∀ x ∈ U, (U.filter (fun y => x ≠ y ∧ arc x y)).card ≤ b)
    (henough : k = 0 ∨ (k - 1) * (2 * b + 1) < U.card) :
    ∃ W ⊆ U, W.card = k ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬arc x y := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hlarge : k * (2 * b + 1) < U.card := by
      simpa using henough
    obtain ⟨x, hx, hlow⟩ := low_conflict_degree U arc b
      (Finset.card_pos.mp (by omega)) hout
    let blocked := insert x (U.filter (Conflict arc x))
    have hsub : blocked ⊆ U :=
      Finset.insert_subset hx (Finset.filter_subset _ _)
    have hblocked : blocked.card ≤ 2 * b + 1 := by
      have hins := Finset.card_insert_le (s := U.filter (Conflict arc x)) (a := x)
      dsimp [blocked]
      omega
    let rest := U \ blocked
    have hrs : rest ⊆ U := Finset.sdiff_subset
    have hrest : rest.card = U.card - blocked.card := Finset.card_sdiff hsub
    have hnew : k = 0 ∨ (k - 1) * (2 * b + 1) < rest.card := by
      by_cases h : k = 0
      · exact Or.inl h
      · right
        have hk : k = (k - 1) + 1 := by omega
        have hprod : k * (2 * b + 1) = (k - 1) * (2 * b + 1) + (2 * b + 1) := by
          conv_lhs => rw [hk]
          rw [Nat.add_mul, Nat.one_mul]
        omega
    obtain ⟨W, hW, hcard, hpair⟩ := ih rest (fun y hy => by
      apply (Finset.card_le_card ?_).trans (hout y (hrs hy))
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hrs hz'.1, hz'.2⟩) hnew
    have hnW : x ∉ W := by
      intro hw
      exact (Finset.mem_sdiff.mp (hW hw)).2 (Finset.mem_insert_self _ _)
    refine ⟨insert x W, Finset.insert_subset hx (hW.trans hrs), ?_, ?_⟩
    · simp [Finset.card_insert_of_not_mem hnW, hcard]
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with rfl | huW
      · rcases Finset.mem_insert.mp hv with rfl | hvW
        · exact (hne rfl).elim
        · intro harc
          have hh := Finset.mem_sdiff.mp (hW hvW)
          apply hh.2
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hh.1, hne, Or.inl harc⟩)
      · rcases Finset.mem_insert.mp hv with rfl | hvW
        · intro harc
          have hh := Finset.mem_sdiff.mp (hW huW)
          apply hh.2
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hh.1, hne.symm, Or.inr harc⟩)
        · exact hpair u huW v hvW hne

end Conflicts

section SignatureColoring

variable {V J : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Combining separately colored classes of a preliminary coloring. -/
theorem color_layers (adj : V → V → Prop) (U : Finset V) (f : V → ℕ)
    (n A : ℕ) (hf : ∀ x ∈ U, f x < n)
    (hcolor : ∀ i < n, ColorableOn adj (U.filter (fun x => f x = i)) A) :
    ColorableOn adj U (n * A) := by
  classical
  let c (i : ℕ) : V → ℕ := if hi : i < n then (hcolor i hi).choose else fun _ => 0
  have hc (i : ℕ) (hi : i < n) : c i = (hcolor i hi).choose := by
    exact dif_pos hi
  have hlocal {x : V} (hx : x ∈ U) : c (f x) x < A := by
    let hi := hf x hx
    rw [hc (f x) hi]
    exact (hcolor (f x) hi).choose_spec.1 x (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  have hend {x : V} (hx : x ∈ U) :
      f x * A + c (f x) x < (f x + 1) * A := by
    rw [Nat.add_mul, Nat.one_mul]
    have := hlocal hx
    omega
  refine ⟨fun x => f x * A + c (f x) x, ?_, ?_⟩
  · intro x hx
    exact (hend hx).trans_le (Nat.mul_le_mul_right A (hf x hx))
  · intro x hx y hy hxy he
    change f x * A + c (f x) x = f y * A + c (f y) y at he
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · have hh := (hend hx).trans_le (Nat.mul_le_mul_right A hlt)
      omega
    · let hi := hf x hx
      have hlocalProper := (hcolor (f x) hi).choose_spec.2 x
        (Finset.mem_filter.mpr ⟨hx, rfl⟩) y (Finset.mem_filter.mpr ⟨hy, heq.symm⟩) hxy
      have hSame : c (f x) x = c (f x) y := by
        rw [← heq] at he
        exact Nat.add_left_cancel he
      rw [hc (f x) hi] at hSame
      exact hlocalProper hSame
    · have hh := (hend hy).trans_le (Nat.mul_le_mul_right A hgt)
      omega

theorem color_union (adj : V → V → Prop) {S T : Finset V} {b c : ℕ}
    (hS : ColorableOn adj S b) (hT : ColorableOn adj T c) :
    ColorableOn adj (S ∪ T) (b + c) := by
  obtain ⟨f, hf, hfProper⟩ := hS
  obtain ⟨g, hg, hgProper⟩ := hT
  let p (x : V) := if x ∈ S then f x else b + g x
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ S
    · have := hf x h
      simp only [p, if_pos h]
      omega
    · have := hg x ((Finset.mem_union.mp hx).resolve_left h)
      simp only [p, if_neg h]
      omega
  · intro x hx y hy hxy he
    by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S
    · apply hfProper x hxs y hys hxy
      simpa [p, hxs, hys] using he
    · have := hf x hxs
      simp only [p, if_pos hxs, if_neg hys] at he
      omega
    · have := hf y hys
      simp only [p, if_neg hxs, if_pos hys] at he
      omega
    · apply hgProper x ((Finset.mem_union.mp hx).resolve_left hxs)
        y ((Finset.mem_union.mp hy).resolve_left hys) hxy
      have he' : b + g x = b + g y := by simpa [p, hxs, hys] using he
      exact Nat.add_left_cancel he'

def neighborSignatures [DecidableEq J] (adj : V → V → Prop) [DecidableRel adj]
    (lab : V → J) (U : Finset V) (x : V) : Finset J :=
  (U.filter (adj x)).image lab

omit [DecidableEq V] in
/-- The step that takes a preliminary coloring removing one marked
neighbor signature at every vertex and applies the inductive bound. -/
theorem color_when_signature_is_removed [DecidableEq J]
    (adj : V → V → Prop) [DecidableRel adj] (lab : V → J) (H U : Finset V)
    (d A n : ℕ) (hU : U ⊆ H) (hdegree : ∀ x ∈ H,
      (neighborSignatures adj lab H x).card ≤ d + 1)
    (hind : ∀ S ⊆ H, (∀ x ∈ S, (neighborSignatures adj lab S x).card ≤ d) →
      ColorableOn adj S A)
    (marked : V → J) (hmark : ∀ x ∈ U, marked x ∈ neighborSignatures adj lab H x)
    (f : V → ℕ) (hf : ∀ x ∈ U, f x < n)
    (hproper : ∀ x ∈ U, ∀ y ∈ U, adj x y → lab y = marked x → f x ≠ f y) :
    ColorableOn adj U (n * A) := by
  classical
  apply color_layers adj U f n A hf
  intro i _
  let S := U.filter (fun x => f x = i)
  have hsU : S ⊆ U := Finset.filter_subset _ _
  apply hind S (hsU.trans hU)
  intro x hx
  have hsub : neighborSignatures adj lab S x ⊆
      (neighborSignatures adj lab H x).erase (marked x) := by
    intro j hj
    obtain ⟨y, hymem, rfl⟩ := Finset.mem_image.mp hj
    have hy := Finset.mem_filter.mp hymem
    have hne : lab y ≠ marked x := fun he => hproper x (hsU hx) y (hsU hy.1) hy.2 he
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy.1).2.symm)
    exact Finset.mem_erase.mpr ⟨hne,
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hU (hsU hy.1), hy.2⟩, rfl⟩⟩
  have hlarge := hdegree x (hU (hsU hx))
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (hmark x (hsU hx))] at hbound
  omega

/-- The deficient-vertex pruning bound of Section 5. -/
theorem color_deficient [DecidableEq J]
    (adj : V → V → Prop) [DecidableRel adj] (hloop : Irreflexive adj)
    (lab : V → J) (H U : Finset V) (d A m : ℕ) (hm : 1 ≤ m)
    (hU : U ⊆ H) (hdegree : ∀ x ∈ H, (neighborSignatures adj lab H x).card ≤ d + 1)
    (hind : ∀ S ⊆ H, (∀ x ∈ S, (neighborSignatures adj lab S x).card ≤ d) →
      ColorableOn adj S A)
    (marked : V → J) (hmark : ∀ x ∈ U, marked x ∈ neighborSignatures adj lab H x)
    (hfew : ∀ x ∈ U, (H.filter (fun y => adj x y ∧ lab y = marked x)).card < m) :
    ColorableOn adj U ((2 * m - 1) * A) := by
  classical
  let arc (x y : V) := adj x y ∧ lab y = marked x
  have hb : ∀ x ∈ U, (U.filter (fun y => x ≠ y ∧ arc x y)).card ≤ m - 1 := by
    intro x hx
    have hle : (U.filter (fun y => x ≠ y ∧ arc x y)).card ≤ (H.filter (arc x)).card :=
      Finset.card_le_card (fun y hy =>
        have hh := Finset.mem_filter.mp hy
        Finset.mem_filter.mpr ⟨hU hh.1, hh.2.2⟩)
    have hh := hfew x hx
    change (H.filter (arc x)).card < m at hh
    omega
  obtain ⟨f, hfc, hfp⟩ := color_conflicts U arc (m - 1) hb
  have hnum : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  rw [← hnum]
  apply color_when_signature_is_removed adj lab H U d A _ hU hdegree hind marked hmark f hfc
  intro x hx y hy hxy hsig
  have hne : x ≠ y := fun he => hloop x (he ▸ hxy)
  exact hfp x hx y hy ⟨hne, Or.inl ⟨hxy, hsig⟩⟩

/-- The representative-neighborhood bound \(bd+1+(2bd+1)A_{d-1}\)
of Section 5, with the signature budget written as \(d+1\).
Here \(Z\) contains the representatives and \(U\) contains vertices
with a neighbor in \(Z\). -/
theorem color_representative_neighborhood [DecidableEq J]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj)
    (hloop : Irreflexive adj)
    (lab : V → J) (H Z U : Finset V) (d A b : ℕ)
    (hZ : Z ⊆ H) (hU : U ⊆ H)
    (hdegree : ∀ x ∈ H, (neighborSignatures adj lab H x).card ≤ d + 1)
    (hind : ∀ S ⊆ H, (∀ x ∈ S, (neighborSignatures adj lab S x).card ≤ d) →
      ColorableOn adj S A)
    (hproper : ∀ x ∈ H, ∀ y ∈ H, adj x y → lab x ≠ lab y)
    (hb : ∀ j, (Z.filter (fun z => lab z = j)).card ≤ b)
    (hchoose : ∀ x ∈ U, ∃ z ∈ Z, adj x z) :
    ColorableOn adj (Z ∪ U) (b * (d + 1) + 1 + (2 * (b * (d + 1)) + 1) * A) := by
  classical
  have hZcol : ColorableOn adj Z (b * (d + 1) + 1) := by
    apply color_of_degeneracy adj hsym hloop
    intro S hS hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    let N := S.filter (adj x)
    let F := neighborSignatures adj lab H x
    have hmap : (N : Set V).MapsTo lab F := by
      intro y hy
      have hh := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hZ (hS hh.1), hh.2⟩, rfl⟩
    have hpart := Finset.card_eq_sum_card_fiberwise hmap
    change N.card ≤ _
    rw [hpart]
    calc
      _ ≤ ∑ _j ∈ F, b := Finset.sum_le_sum fun j _ => by
        apply (Finset.card_le_card ?_).trans (hb j)
        intro y hy
        have hh := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hh.1).1, hh.2⟩
      _ = F.card * b := by simp
      _ ≤ b * (d + 1) := by
        rw [Nat.mul_comm F.card b]
        exact Nat.mul_le_mul_left b (hdegree x (hZ (hS hx)))
  let arc (p q : J) : Prop :=
    q ∈ (Z.filter (fun z => lab z = p)).biUnion (neighborSignatures adj lab H)
  let names := H.image lab
  have hname (x : V) (hx : x ∈ H) : lab x ∈ names := Finset.mem_image_of_mem lab hx
  have hcap (p : J) : (names.filter (fun q => p ≠ q ∧ arc p q)).card ≤ b * (d + 1) := by
    let B := Z.filter (fun z => lab z = p)
    calc
      _ ≤ (B.biUnion (neighborSignatures adj lab H)).card :=
        Finset.card_le_card fun _ hq => (Finset.mem_filter.mp hq).2.2
      _ ≤ ∑ z ∈ B, (neighborSignatures adj lab H z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ B, (d + 1) :=
        Finset.sum_le_sum fun z hz => hdegree z (hZ (Finset.mem_filter.mp hz).1)
      _ = B.card * (d + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right (d + 1) (hb p)
  obtain ⟨f, hfc, hfp⟩ := color_conflicts names arc (b * (d + 1)) (fun p _ => hcap p)
  let z (x : V) : V := if hx : x ∈ U then (hchoose x hx).choose else x
  have hz {x : V} (hx : x ∈ U) : z x ∈ Z ∧ adj x (z x) := by
    simpa [z, hx] using (hchoose x hx).choose_spec
  apply color_union adj hZcol
  refine color_when_signature_is_removed adj lab H U d A _ hU hdegree hind (lab ∘ z)
    ?_ (f ∘ lab) ?_ ?_
  · intro x hx
    exact Finset.mem_image.mpr ⟨z x, Finset.mem_filter.mpr ⟨hZ (hz hx).1, (hz hx).2⟩, rfl⟩
  · exact fun x hx => hfc (lab x) (hname x (hU hx))
  · intro x hx y hy hxy he
    have harc : arc (lab y) (lab x) := by
      apply Finset.mem_biUnion.mpr
      exact ⟨z x, Finset.mem_filter.mpr ⟨(hz hx).1, he.symm⟩,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hU hx, hsym (hz hx).2⟩, rfl⟩⟩
    exact (hfp _ (hname y (hU hy)) _ (hname x (hU hx))
      ⟨(hproper x (hU hx) y (hU hy) hxy).symm, Or.inl harc⟩).symm

end SignatureColoring

section RepeatedSelections

/-- The finite pigeonhole step used for the repeated path selections. -/
theorem repeat_in_fiber {R J : Type*} [DecidableEq J] (rounds : Finset R)
    (allowed : Finset J) (choice : R → J) (h : ℕ)
    (hchoice : ∀ r ∈ rounds, choice r ∈ allowed)
    (hsize : allowed.card * (h - 1) < rounds.card) :
    ∃ j ∈ allowed, h ≤ (rounds.filter (fun r => choice r = j)).card := by
  classical
  by_contra! hsmall
  have hpart :
      rounds.card = ∑ j ∈ allowed, (rounds.filter (fun r => choice r = j)).card :=
    Finset.card_eq_sum_card_fiberwise (f := choice) (fun r hr => hchoice r hr)
  have hbound :
      (∑ j ∈ allowed, (rounds.filter (fun r => choice r = j)).card) ≤
      allowed.card * (h - 1) := by
    calc
      _ ≤ ∑ _j ∈ allowed, (h - 1) :=
        Finset.sum_le_sum fun j hj => by have := hsmall j hj; omega
      _ = _ := by simp
  omega

/-- If a final path has at most four signatures and each signature has
at most \(a\) private indices, \(4a(h-1)+1\) marked rounds force a
shared signature-index pair in at least \(h\) rounds. -/
theorem repeated_private_pair {J I : Type*} [DecidableEq J] [DecidableEq I]
    (a h : ℕ) (sigs : Finset J) (indices : J → Finset I)
    (hsigs : sigs.card ≤ 4) (hinds : ∀ j ∈ sigs, (indices j).card ≤ a)
    (choice : Fin (4 * a * (h - 1) + 1) → J × I)
    (hchoice : ∀ r, (choice r).1 ∈ sigs ∧ (choice r).2 ∈ indices (choice r).1) :
    ∃ j ∈ sigs, ∃ i ∈ indices j,
      h ≤ ((Finset.univ : Finset (Fin (4 * a * (h - 1) + 1))).filter
        (fun r => choice r = (j, i))).card := by
  classical
  let allowed := sigs.biUnion fun j => (indices j).image (Prod.mk j)
  have ha : allowed.card ≤ 4 * a := by
    calc
      allowed.card ≤ ∑ j ∈ sigs, ((indices j).image (Prod.mk j)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ sigs, a :=
        Finset.sum_le_sum fun j hj => Finset.card_image_le.trans (hinds j hj)
      _ = sigs.card * a := by simp
      _ ≤ _ := Nat.mul_le_mul_right a hsigs
  have hm (r : Fin (4 * a * (h - 1) + 1)) : choice r ∈ allowed :=
    Finset.mem_biUnion.mpr ⟨(choice r).1, (hchoice r).1,
      Finset.mem_image.mpr ⟨(choice r).2, (hchoice r).2, rfl⟩⟩
  have hcount : allowed.card * (h - 1) < (Finset.univ :
      Finset (Fin (4 * a * (h - 1) + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (h - 1) ha) (Nat.lt_succ_self _)
  obtain ⟨p, hp, hrepeat⟩ := repeat_in_fiber Finset.univ allowed choice h
    (fun r _ => hm r) hcount
  obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨j, hj, i, hi, hrepeat⟩

end RepeatedSelections

section InducedBranches

variable {V : Type*}

/-- Vertices of a branch of \(T(k,m)\), with the common root omitted. -/
inductive BranchVertex (m : ℕ)
  | parent
  | hub
  | leaf (j : Fin m)

def branchAdj {m : ℕ} : BranchVertex m → BranchVertex m → Prop
  | .parent, .hub | .hub, .parent => True
  | .hub, .leaf _ | .leaf _, .hub => True
  | _, _ => False

def targetAdj {k m : ℕ} :
    Option (Fin k × BranchVertex m) → Option (Fin k × BranchVertex m) → Prop
  | none, none => False
  | none, some j => j.2 = .parent
  | some i, none => i.2 = .parent
  | some i, some j => i.1 = j.1 ∧ branchAdj i.2 j.2

/-- Existence of an induced embedding of the manuscript's tree. -/
def ContainsTarget (adj : V → V → Prop) (k m : ℕ) : Prop :=
  ∃ f : Option (Fin k × BranchVertex m) ↪ V,
    ∀ x y, adj (f x) (f y) ↔ targetAdj x y

structure RootedBranch (adj : V → V → Prop) (root : V) (m : ℕ) where
  image : BranchVertex m ↪ V
  missesRoot : ∀ v, image v ≠ root
  rootEdge : ∀ v, adj root (image v) ↔ v = .parent
  internal : ∀ v w, adj (image v) (image w) ↔ branchAdj v w

/-- Triangle-freeness expressed as independence of each open neighborhood. -/
def IndependentNeighborhoods (adj : V → V → Prop) : Prop :=
  ∀ x y z, adj x y → adj x z → ¬ adj y z

/-- The adjacency checks for a root, its parent and hub, and the hub's leaves. -/
def rootedBranchFromVertices {adj : V → V → Prop} (hsym : Symmetric adj)
    (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {m : ℕ} (root parent hub : V) (leaf : Fin m ↪ V)
    (hrp : adj root parent) (hph : adj parent hub) (hh : hub ≠ root)
    (hrh : ¬adj root hub) (hhl : ∀ i, adj hub (leaf i))
    (hrl : ∀ i, ¬adj root (leaf i)) : RootedBranch adj root m := by
  let f : BranchVertex m → V
    | .parent => parent
    | .hub => hub
    | .leaf j => leaf j
  have hp : parent ≠ root := by
    intro e
    subst parent
    exact hloop root hrp
  have hparentHub : parent ≠ hub := by
    intro e
    subst hub
    exact hloop parent hph
  have hpLeaf (i : Fin m) : parent ≠ leaf i := fun e => hrl i (e ▸ hrp)
  have hhLeaf (i : Fin m) : hub ≠ leaf i := by
    intro e
    exact hloop (leaf i) (e ▸ hhl i)
  have hleaf (i : Fin m) : leaf i ≠ root := fun e => hrh (hsym (e ▸ hhl i))
  have hpNonedge (i : Fin m) : ¬adj parent (leaf i) :=
    htriangle hub parent (leaf i) (hsym hph) (hhl i)
  refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hparentHub hxy).elim
    · exact (hpLeaf _ hxy).elim
    · exact (hparentHub hxy.symm).elim
    · rfl
    · exact (hhLeaf _ hxy).elim
    · exact (hpLeaf _ hxy.symm).elim
    · exact (hhLeaf _ hxy.symm).elim
    · exact congrArg BranchVertex.leaf (leaf.injective hxy)
  · intro x
    cases x
    · exact hp
    · exact hh
    · exact hleaf _
  · intro x
    cases x
    · exact ⟨fun _ => rfl, fun _ => hrp⟩
    · simpa [f] using hrh
    · simpa [f] using hrl _
  · intro x y
    cases x <;> cases y
    · exact iff_false_intro (hloop parent)
    · exact iff_true_intro hph
    · exact iff_false_intro (hpNonedge _)
    · exact iff_true_intro (hsym hph)
    · exact iff_false_intro (hloop hub)
    · exact iff_true_intro (hhl _)
    · exact iff_false_intro (fun h => hpNonedge _ (hsym h))
    · exact iff_true_intro (hsym (hhl _))
    · exact iff_false_intro (htriangle hub _ _ (hhl _) (hhl _))

/-- Disjoint branches at a common root give the target when their
non-root vertices are pairwise anticomplete. -/
theorem assemble_branches {adj : V → V → Prop} (hsym : Symmetric adj)
    (hloop : Irreflexive adj) {k m : ℕ} (root : V)
    (B : Fin k → RootedBranch adj root m)
    (hdisj : ∀ i j, i ≠ j → ∀ v w, (B i).image v ≠ (B j).image w)
    (hanti : ∀ i j, i ≠ j → ∀ v w, ¬ adj ((B i).image v) ((B j).image w)) :
    ContainsTarget adj k m := by
  classical
  let f : Option (Fin k × BranchVertex m) → V
    | none => root
    | some (i, v) => (B i).image v
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩) h
    · rfl
    · exact ((B j).missesRoot w h.symm).elim
    · exact ((B i).missesRoot v h).elim
    · by_cases hij : i = j
      · subst j
        exact congrArg (fun u => some (i, u)) ((B i).image.injective h)
      · exact (hdisj i j hij v w h).elim
  · rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩)
    · exact iff_false_intro (hloop root)
    · exact (B j).rootEdge w
    · change adj ((B i).image v) root ↔ v = .parent
      exact ⟨fun he => ((B i).rootEdge v).mp (hsym he),
        fun he => hsym (((B i).rootEdge v).mpr he)⟩
    · change adj ((B i).image v) ((B j).image w) ↔ i = j ∧ branchAdj v w
      by_cases hij : i = j
      · subst j
        simpa using (B i).internal v w
      · simp [hij, hanti i j hij v w]

/-- The last conflict-graph step. One can keep exactly \(k\) branches
from any sufficiently large family when all cross-branch defects are
covered by directed conflicts of bounded out-degree. -/
theorem assemble_after_conflicts {adj : V → V → Prop} (hsym : Symmetric adj)
    (hloop : Irreflexive adj) {r k m : ℕ} (root : V)
    (B : Fin r → RootedBranch adj root m) (arc : Fin r → Fin r → Prop)
    [DecidableRel arc] (b : ℕ)
    (hout : ∀ i, ((Finset.univ : Finset (Fin r)).filter (fun j => i ≠ j ∧ arc i j)).card ≤ b)
    (henough : (k - 1) * (2 * b + 1) < r)
    (hclean : ∀ i j, i ≠ j → ¬arc i j → ¬arc j i → ∀ v w,
      (B i).image v ≠ (B j).image w ∧ ¬adj ((B i).image v) ((B j).image w)) :
    ContainsTarget adj k m := by
  obtain ⟨W, _, hW, hpair⟩ := select_compatible Finset.univ arc b k (fun i _ => hout i)
    (Or.inr (by simpa using henough))
  let e := (Finset.equivFinOfCardEq hW).symm
  have hclean' (i j : Fin k) (hij : i ≠ j) (v w : BranchVertex m) :
      (B (e i)).image v ≠ (B (e j)).image w ∧
        ¬adj ((B (e i)).image v) ((B (e j)).image w) := by
    have hne : (e i : Fin r) ≠ (e j : Fin r) :=
      fun he => hij (e.injective (Subtype.ext he))
    exact hclean _ _ hne (hpair _ (e i).property _ (e j).property hne)
      (hpair _ (e j).property _ (e i).property hne.symm) v w
  exact assemble_branches hsym hloop root (fun i => B (e i))
    (fun i j hij v w => (hclean' i j hij v w).1)
    (fun i j hij v w => (hclean' i j hij v w).2)

end InducedBranches

section SeedExtraction

variable {V : Type*} [DecidableEq V]

/-- The two sides of one biclique seed and their adjacency in the host. -/
structure Seed (adj : V → V → Prop) (s : ℕ) where
  left : Finset V
  right : Finset V
  leftSize : left.card = s
  rightSize : right.card = s
  disjoint : Disjoint left right
  leftIndependent : ∀ x ∈ left, ∀ y ∈ left, ¬adj x y
  rightIndependent : ∀ x ∈ right, ∀ y ∈ right, ¬adj x y
  complete : ∀ x ∈ left, ∀ y ∈ right, adj x y

def Seed.vertices {adj : V → V → Prop} {s : ℕ} (S : Seed adj s) : Finset V :=
  S.left ∪ S.right

def Seed.swap {adj : V → V → Prop} {s : ℕ} (S : Seed adj s) (hsym : Symmetric adj) :
    Seed adj s :=
  ⟨S.right, S.left, S.rightSize, S.leftSize, S.disjoint.symm, S.rightIndependent,
    S.leftIndependent, fun _ xh _ yh => hsym (S.complete _ yh _ xh)⟩

theorem Seed.swap_vertices {adj : V → V → Prop} {s : ℕ} (S : Seed adj s)
    (hsym : Symmetric adj) : (S.swap hsym).vertices = S.vertices :=
  Finset.union_comm _ _

omit [DecidableEq V] in
private theorem leaves_in_finset {m : ℕ} (F : Finset V) (hf : m ≤ F.card) :
    ∃ leaf : Fin m ↪ V, ∀ i, leaf i ∈ F := by
  obtain ⟨W, hw, hc⟩ := Finset.exists_subset_card_eq hf
  let e := (Finset.equivFinOfCardEq hc).symm
  exact ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
    fun j => hw (e j).property⟩

private theorem branch_inside_seed_of_left_contact {adj : V → V → Prop}
    [DecidableRel adj] (hsym : Symmetric adj)
    (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {s m : ℕ} (hm : 1 ≤ m) (hsize : 2 * m - 1 ≤ s)
    (S : Seed adj s) (root : V) (hout : root ∉ S.vertices)
    {p : V} (hp : p ∈ S.left) (hrp : adj root p)
    (hfew : (S.vertices.filter (adj root)).card ≤ m - 1) :
    ∃ B : RootedBranch adj root m, ∀ v, B.image v ∈ S.vertices := by
  have hright : S.right.Nonempty := Finset.card_pos.mp (by rw [S.rightSize]; omega)
  obtain ⟨w, hw⟩ := hright
  have hph := S.complete p hp w hw
  have hwS : w ∈ S.vertices := Finset.mem_union_right _ hw
  have hrw : ¬adj root w := fun he => htriangle root p w hrp he hph
  let missed := S.left.filter (fun v => ¬adj root v)
  have hseen : (S.left.filter (adj root)).card ≤ m - 1 := by
    apply (Finset.card_le_card ?_).trans hfew
    intro v hv
    have h := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h.1, h.2⟩
  have hdiff : missed = S.left \ S.left.filter (adj root) := by
    ext v
    by_cases hin : v ∈ S.left <;> simp [missed, hin]
  have hcard : m ≤ missed.card := by
    rw [hdiff, Finset.card_sdiff (Finset.filter_subset _ _), S.leftSize]
    omega
  obtain ⟨leaf, hl⟩ := leaves_in_finset missed hcard
  have hl' (j : Fin m) := Finset.mem_filter.mp (hl j)
  let B := rootedBranchFromVertices hsym hloop htriangle root p w leaf hrp hph
    (fun e => hout (e ▸ hwS)) hrw (fun j => hsym (S.complete _ (hl' j).1 w hw))
    (fun j => (hl' j).2)
  refine ⟨B, ?_⟩
  intro v
  cases v
  · exact Finset.mem_union_left _ hp
  · exact hwS
  · exact Finset.mem_union_left _ (hl' _).1

/-- The root-switch step: a port with at most \(m-1\) neighbors in a
seed can serve as a root of a branch contained entirely in the seed. -/
theorem branch_inside_seed_from_low_port {adj : V → V → Prop} [DecidableRel adj]
    (hsym : Symmetric adj) (hloop : Irreflexive adj)
    (htriangle : IndependentNeighborhoods adj) {s m : ℕ} (hm : 1 ≤ m) (hsize : 2 * m - 1 ≤ s)
    (S : Seed adj s) (root : V) (hout : root ∉ S.vertices)
    (htouch : ∃ p ∈ S.vertices, adj root p)
    (hfew : (S.vertices.filter (adj root)).card ≤ m - 1) :
    ∃ B : RootedBranch adj root m, ∀ v, B.image v ∈ S.vertices := by
  obtain ⟨p, hp, hrp⟩ := htouch
  rcases Finset.mem_union.mp hp with hl | hr
  · exact branch_inside_seed_of_left_contact hsym hloop htriangle hm hsize S root hout
      hl hrp hfew
  · have h := (S.swap_vertices hsym)
    obtain ⟨B, hB⟩ := branch_inside_seed_of_left_contact hsym hloop htriangle hm hsize
      (S.swap hsym) root (h.symm ▸ hout) hr hrp (h.symm ▸ hfew)
    exact ⟨B, fun v => h ▸ hB v⟩

private theorem branch_through_parent_left {adj : V → V → Prop}
    (hsym : Symmetric adj) (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {s m : ℕ} (hsize : m ≤ s) (S : Seed adj s) (root parent : V)
    (hout : root ∉ S.vertices) (hmiss : ∀ v ∈ S.vertices, ¬adj root v)
    (hrp : adj root parent) {w : V} (hw : w ∈ S.left) (hpw : adj parent w) :
    ∃ B : RootedBranch adj root m,
      B.image .parent = parent ∧ ∀ v, v ≠ .parent → B.image v ∈ S.vertices := by
  have hcard := S.rightSize.symm ▸ hsize
  obtain ⟨leaf, hl⟩ := leaves_in_finset S.right hcard
  have hwS : w ∈ S.vertices := Finset.mem_union_left _ hw
  let B := rootedBranchFromVertices hsym hloop htriangle root parent w leaf hrp hpw
    (fun e => hout (e ▸ hwS)) (hmiss w hwS) (fun j => S.complete w hw _ (hl j))
    (fun j => hmiss _ (Finset.mem_union_right _ (hl j)))
  refine ⟨B, rfl, ?_⟩
  intro v hne
  cases v
  · exact (hne rfl).elim
  · exact hwS
  · exact Finset.mem_union_right _ (hl _)

/-- A length-two route to a seed gives one branch whose hub and leaves
lie in the seed. This is the branch used at the final surviving vertex. -/
theorem branch_through_parent {adj : V → V → Prop}
    (hsym : Symmetric adj) (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {s m : ℕ} (hsize : m ≤ s) (S : Seed adj s) (root parent : V)
    (hout : root ∉ S.vertices) (hmiss : ∀ v ∈ S.vertices, ¬adj root v)
    (hrp : adj root parent) (htouch : ∃ w ∈ S.vertices, adj parent w) :
    ∃ B : RootedBranch adj root m,
      B.image .parent = parent ∧ ∀ v, v ≠ .parent → B.image v ∈ S.vertices := by
  obtain ⟨w, hw, hpw⟩ := htouch
  rcases Finset.mem_union.mp hw with hl | hr
  · exact branch_through_parent_left hsym hloop htriangle hsize S root parent hout hmiss
      hrp hl hpw
  · have h := (S.swap_vertices hsym)
    obtain ⟨B, hb, hB⟩ := branch_through_parent_left hsym hloop htriangle hsize
      (S.swap hsym) root parent (h.symm ▸ hout) (h.symm ▸ hmiss) hrp hr hpw
    exact ⟨B, hb, fun v hv => h ▸ hB v hv⟩

/-- The extraction at the final vertex of Section 6, starting from
the cores and low-contact parents supplied by the deletion rounds. -/
theorem extract_from_low_contact_cores {adj : V → V → Prop} [DecidableRel adj]
    (hsym : Symmetric adj) (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {k m s r : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hsize : 2 * m - 1 ≤ s)
    (hr : (k - 1) * (2 * k - 3) < r)
    (root : V) (S : Fin r → Seed adj s) (p : Fin r → V)
    (hroot : ∀ i, root ∉ (S i).vertices)
    (hmiss : ∀ i, ∀ v ∈ (S i).vertices, ¬adj root v)
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ (S i).vertices, ∀ v ∈ (S j).vertices,
      u ≠ v ∧ ¬adj u v)
    (hparent : ∀ i, adj root (p i))
    (htouch : ∀ i, ∃ v ∈ (S i).vertices, adj (p i) v)
    (hfew : ∀ i j, ((S j).vertices.filter (adj (p i))).card ≤ m - 1) :
    ContainsTarget adj k m := by
  classical
  by_contra hno
  let arc (i j : Fin r) := ∃ v ∈ (S j).vertices, adj (p i) v
  have hpOut (i j : Fin r) : p i ∉ (S j).vertices :=
    fun hx => hmiss j (p i) hx (hparent i)
  have hcounts (i : Fin r) :
      ((Finset.univ : Finset (Fin r)).filter (arc i)).card ≤ k - 1 := by
    by_contra hbad
    have hcard : k ≤ ((Finset.univ : Finset (Fin r)).filter (arc i)).card := by omega
    obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hcard
    let e := (Finset.equivFinOfCardEq hJc).symm
    have hbranches (a : Fin k) :
        ∃ B : RootedBranch adj (p i) m, ∀ v, B.image v ∈ (S (e a)).vertices :=
      branch_inside_seed_from_low_port hsym hloop htriangle hm hsize (S (e a))
        (p i) (hpOut i (e a)) (Finset.mem_filter.mp (hJ (e a).property)).2 (hfew i (e a))
    choose Q hQ using hbranches
    have hsep (a b : Fin k) (hab : a ≠ b) (v w : BranchVertex m) :
        (Q a).image v ≠ (Q b).image w ∧ ¬adj ((Q a).image v) ((Q b).image w) :=
      hcores (e a) (e b) (fun he => hab (e.injective (Subtype.ext he)))
        _ (hQ a v) _ (hQ b w)
    exact hno (assemble_branches hsym hloop (p i) Q
      (fun a b hab v w => (hsep a b hab v w).1)
      (fun a b hab v w => (hsep a b hab v w).2))
  have hbound (i : Fin r) :
      ((Finset.univ : Finset (Fin r)).filter (fun j => i ≠ j ∧ arc i j)).card ≤ k - 2 := by
    let seen := (Finset.univ : Finset (Fin r)).filter (arc i)
    have hii : i ∈ seen := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch i⟩
    have hsub : ((Finset.univ : Finset (Fin r)).filter (fun j => i ≠ j ∧ arc i j)) ⊆
        seen.erase i := by
      intro j hj
      have h := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨h.2.1.symm, Finset.mem_filter.mpr ⟨h.1, h.2.2⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hii] at hcard
    have htot : seen.card ≤ k - 1 := hcounts i
    omega
  have hbranches (i : Fin r) :
      ∃ B : RootedBranch adj root m,
        B.image .parent = p i ∧ ∀ v, v ≠ .parent → B.image v ∈ (S i).vertices :=
    branch_through_parent hsym hloop htriangle (by omega) (S i) root (p i)
      (hroot i) (hmiss i) (hparent i) (htouch i)
  choose B hB using hbranches
  apply hno
  apply assemble_after_conflicts hsym hloop root B arc (k - 2) hbound
  · rwa [show 2 * (k - 2) + 1 = 2 * k - 3 by omega]
  · intro i j hij hi hj v w
    by_cases hv : v = BranchVertex.parent
    · subst v
      rw [(hB i).1]
      by_cases hw : w = BranchVertex.parent
      · subst w
        rw [(hB j).1]
        refine ⟨?_, htriangle root (p i) (p j) (hparent i) (hparent j)⟩
        intro he
        obtain ⟨z, hz, hj⟩ := htouch j
        exact hi ⟨z, hz, he.symm ▸ hj⟩
      · have hmem := (hB j).2 w hw
        exact ⟨fun he => hpOut i j (he.symm ▸ hmem), fun he => hi ⟨_, hmem, he⟩⟩
    · have hmem := (hB i).2 v hv
      by_cases hw : w = BranchVertex.parent
      · subst w
        rw [(hB j).1]
        exact ⟨fun he => hpOut j i (he ▸ hmem), fun he => hj ⟨_, hmem, hsym he⟩⟩
      · exact hcores i j hij _ hmem _ ((hB j).2 w hw)

end SeedExtraction

section PackingRounds

variable {V : Type*} [DecidableEq V]

/-- Distance greater than two, measured in the ambient graph. -/
def FarFrom (adj : V → V → Prop) (S : Finset V) (x : V) : Prop :=
  ∀ w ∈ S, x ≠ w ∧ ¬adj x w ∧ ¬∃ p, adj x p ∧ adj p w

def SeparatedPair {adj : V → V → Prop} {s : ℕ} (S T : Seed adj s) : Prop :=
  ∀ x ∈ T.vertices, FarFrom adj S.vertices x

noncomputable def farVertices {adj : V → V → Prop} {s : ℕ}
    (U : Finset V) (P : List (Seed adj s)) : Finset V := by
  classical
  exact U.filter (fun x => ∀ S ∈ P, FarFrom adj S.vertices x)

/-- Every finite pool admits a separated packing whose far remainder
has no seed. -/
theorem exists_separated_packing {adj : V → V → Prop} {s : ℕ}
    (hs : 1 ≤ s) (U : Finset V) :
    ∃ P : List (Seed adj s), (∀ S ∈ P, S.vertices ⊆ U) ∧
      P.Pairwise SeparatedPair ∧ ∀ S : Seed adj s, ¬ S.vertices ⊆ farVertices U P := by
  classical
  refine Finset.strongInductionOn U ?_
  intro W ih
  by_cases he : ∃ S : Seed adj s, S.vertices ⊆ W
  · obtain ⟨S, hS⟩ := he
    let T := W.filter (FarFrom adj S.vertices)
    have hTW : T ⊆ W := Finset.filter_subset _ _
    have hleft : S.left.Nonempty := Finset.card_pos.mp (by rw [S.leftSize]; omega)
    obtain ⟨w, hw⟩ := hleft
    have hwS : w ∈ S.vertices := Finset.mem_union_left _ hw
    have hlt : T ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hTW, by
      intro h
      have hfar := (Finset.mem_filter.mp (h.symm ▸ hS hwS : w ∈ T)).2
      exact (hfar w hwS).1 rfl⟩
    obtain ⟨Q, hQ, hp, hfarQ⟩ := ih T hlt
    refine ⟨S :: Q, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
    · intro K hK
      rcases List.mem_cons.mp hK with rfl | hK
      · exact hS
      · exact (hQ K hK).trans hTW
    · intro K hK x hx
      exact (Finset.mem_filter.mp (hQ K hK hx)).2
    · intro K hK
      apply hfarQ K
      intro x hx
      have h := Finset.mem_filter.mp (hK hx : x ∈ farVertices W (S :: Q))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1, h.2 S (by simp)⟩,
        fun I hI => h.2 I (List.mem_cons_of_mem _ hI)⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    intro S hS
    exact he ⟨S, hS.trans (Finset.filter_subset _ _)⟩

/-- A vertex in the closed neighborhood of the rich extension of a seed.
This uses only adjacency and seed contacts in the fixed host graph. -/
def RemovedByRich {adj : V → V → Prop} [DecidableRel adj] {s : ℕ}
    (S : Seed adj s) (m : ℕ) (x : V) : Prop :=
  x ∈ S.vertices ∨ (∃ w ∈ S.vertices, adj x w) ∨
    ∃ p, adj x p ∧ m ≤ (S.vertices.filter (adj p)).card

noncomputable def richVertices {adj : V → V → Prop} [DecidableRel adj] {s : ℕ}
    (U : Finset V) (P : List (Seed adj s)) (m : ℕ) : Finset V := by
  classical
  exact U.filter (fun x => ∃ S ∈ P, RemovedByRich S m x)

omit [DecidableEq V] in
private theorem color_subset {adj : V → V → Prop} {U W : Finset V} {n : ℕ}
    (h : U ⊆ W) (hc : ColorableOn adj W n) : ColorableOn adj U n := by
  obtain ⟨c, hc, hp⟩ := hc
  exact ⟨c, fun x hx => hc x (h hx), fun x hx y hy => hp x (h hx) y (h hy)⟩

/-- Section 6. Given the uniform sparse and rich-neighborhood
coloring bounds, the packing rounds imply the stated global bound. -/
theorem color_from_sparse_and_rich_bounds {adj : V → V → Prop} [DecidableRel adj]
    (hsym : Symmetric adj) (hloop : Irreflexive adj) (htriangle : IndependentNeighborhoods adj)
    {k m s : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hsize : 2 * m - 1 ≤ s)
    (W : Finset V) (R D : ℕ) (hfree : ¬ContainsTarget adj k m)
    (hsparse : ∀ U ⊆ W, (∀ S : Seed adj s, ¬S.vertices ⊆ U) → ColorableOn adj U D)
    (hrich : ∀ U ⊆ W, ∀ P : List (Seed adj s), (∀ S ∈ P, S.vertices ⊆ U) →
      P.Pairwise SeparatedPair → ColorableOn adj (richVertices U P m) R) :
    ColorableOn adj W (((k - 1) * (2 * k - 3) + 1) * (R + D)) := by
  classical
  let r := (k - 1) * (2 * k - 3) + 1
  let pack (U : Finset V) :=
    (exists_separated_packing (adj := adj) (s := s) (by omega) U).choose
  have hpack (U : Finset V) : (∀ S ∈ pack U, S.vertices ⊆ U) ∧
      (pack U).Pairwise SeparatedPair ∧
      ∀ S : Seed adj s, ¬S.vertices ⊆ farVertices U (pack U) :=
    (exists_separated_packing (by omega) U).choose_spec
  let remove (U : Finset V) := richVertices U (pack U) m ∪ farVertices U (pack U)
  let layer (i : ℕ) : Finset V :=
    Nat.rec W (fun _ prev => prev \ remove prev) i
  have hsuc (i : ℕ) : layer (i + 1) ⊆ layer i := Finset.sdiff_subset
  have hmono : Antitone layer := antitone_nat_of_succ_le hsuc
  have hbase (i : ℕ) : layer i ⊆ W := hmono (Nat.zero_le i)
  have hcumulative (i : ℕ) : ColorableOn adj (W \ layer i) (i * (R + D)) := by
    induction i with
    | zero =>
      have he : W \ layer 0 = ∅ := by change W \ W = ∅; simp
      rw [he]
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ i ih =>
      have hround : ColorableOn adj (remove (layer i)) (R + D) :=
        color_union adj
          (hrich _ (hbase i) _ (hpack _).1 (hpack _).2.1)
          (hsparse _ ((Finset.filter_subset _ _).trans (hbase i)) (hpack _).2.2)
      have hsub : W \ layer (i + 1) ⊆ (W \ layer i) ∪ remove (layer i) := by
        intro x hx
        have hw : x ∈ W ∧ x ∉ layer (i + 1) := Finset.mem_sdiff.mp hx
        rcases Classical.em (x ∈ layer i) with hxi | hxi
        · have hrm : x ∈ remove (layer i) := Classical.byContradiction fun hn =>
            hw.2 (Finset.mem_sdiff.mpr ⟨hxi, hn⟩)
          exact Finset.mem_union_right _ hrm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw.1, hxi⟩)
      rw [Nat.succ_mul]
      exact color_subset hsub (color_union adj ih hround)
  apply Classical.byContradiction
  intro hbad
  have hnon : (layer r).Nonempty := by
    apply Classical.byContradiction
    intro hn
    have hn' := Finset.not_nonempty_iff_eq_empty.mp hn
    have hC := hcumulative r
    rw [hn', Finset.sdiff_empty] at hC
    exact hbad hC
  obtain ⟨x, hx⟩ := hnon
  have hxstep (i : Fin r) : x ∈ layer (i.val + 1) :=
    hmono (Nat.succ_le_of_lt i.isLt) hx
  have hsurv {i : ℕ} {v : V} (hv : v ∈ layer (i + 1)) {S : Seed adj s}
      (hS : S ∈ pack (layer i)) : ¬ RemovedByRich S m v := by
    intro hrm
    have h := Finset.mem_sdiff.mp hv
    exact h.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, ⟨S, hS, hrm⟩⟩))
  have hchoices (i : Fin r) : ∃ S ∈ pack (layer i.val), ∃ p,
      adj x p ∧ ∃ w ∈ S.vertices, adj p w := by
    have hxround := Finset.mem_sdiff.mp (hxstep i)
    have hfar : ¬∀ S ∈ pack (layer i.val), FarFrom adj S.vertices x :=
      fun hall => hxround.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxround.1, hall⟩))
    push_neg at hfar
    obtain ⟨S, hS, hSfar⟩ := hfar
    have hclean := hsurv (hxstep i) hS
    refine ⟨S, hS, ?_⟩
    apply Classical.byContradiction
    intro hp
    apply hSfar
    intro w hw
    refine ⟨fun he => hclean (Or.inl (he.symm ▸ hw)),
      fun he => hclean (Or.inr (Or.inl ⟨w, hw, he⟩)), ?_⟩
    rintro ⟨p, hxp, hpw⟩
    exact hp ⟨p, hxp, w, hw, hpw⟩
  choose S hS p hp using hchoices
  have hsep (i j : Fin r) (hij : i.val < j.val) (u : V) (hu : u ∈ (S i).vertices)
      (v : V) (hv : v ∈ (S j).vertices) : u ≠ v ∧ ¬adj u v := by
    have hvj : v ∈ layer j.val := (hpack _).1 (S j) (hS j) hv
    have hvi : v ∈ layer (i.val + 1) := hmono (Nat.succ_le_of_lt hij) hvj
    have hm := hsurv hvi (hS i)
    exact ⟨fun he => hm (Or.inl (he ▸ hu)),
      fun he => hm (Or.inr (Or.inl ⟨u, hu, hsym he⟩))⟩
  apply hfree
  refine extract_from_low_contact_cores hsym hloop htriangle hk hm hsize
      (Nat.lt_succ_self _) x S p ?_ ?_ ?_ (fun i => (hp i).1) (fun i => (hp i).2) ?_
  · exact fun i h => hsurv (hxstep i) (hS i) (Or.inl h)
  · exact fun i v hv he => hsurv (hxstep i) (hS i) (Or.inr (Or.inl ⟨v, hv, he⟩))
  · intro i j hne u hu v hv
    have hne' : i.val ≠ j.val := fun he => hne (Fin.ext he)
    rcases lt_or_gt_of_ne hne' with hij | hji
    · exact hsep i j hij u hu v hv
    · have h := hsep j i hji v hv u hu
      exact ⟨h.1.symm, fun he => h.2 (hsym he)⟩
  · intro i j
    have hlt : ¬m ≤ ((S j).vertices.filter (adj (p i))).card :=
      fun he => hsurv (hxstep j) (hS j) (Or.inr (Or.inr ⟨p i, (hp i).1, he⟩))
    omega

end PackingRounds

section Shattering

variable {V : Type*} [DecidableEq V]

/-- An open-neighborhood form of shattering for a finite set of vertices. -/
def ShatteredByNeighborhoods (adj : V → V → Prop) (A : Finset V) : Prop :=
  ∀ S ⊆ A, ∃ w, ∀ v ∈ A, adj w v ↔ v ∈ S

private abbrev Mark (k b : ℕ) := Bool ⊕ (Fin k ⊕ Fin b)

private def wanted {k m b : ℕ} (code : Fin m ↪ (Fin b → Bool))
    (i : Fin k) (j : Option (Fin m)) : Mark k b → Prop
  | .inl false => j = none
  | .inl true => True
  | .inr (.inl l) => l = i
  | .inr (.inr z) => match j with
    | none => False
    | some u => code u z = true

/-- The shattering obstruction of Section 3. The parameter \(b\)
counts the distinguishing vertices, so any \(b\) with \(2^b\ge m\)
works, including \(\lceil\log_2 m\rceil\). -/
theorem target_from_shattering {adj : V → V → Prop} (hsym : Symmetric adj)
    (hloop : Irreflexive adj) (htri : IndependentNeighborhoods adj)
    {k m b : ℕ} (hbits : m ≤ 2 ^ b) (A : Finset V) (hcard : k + 2 + b ≤ A.card)
    (hsh : ShatteredByNeighborhoods adj A) : ContainsTarget adj k m := by
  classical
  have hmarks : Fintype.card (Mark k b) ≤ A.card := by
    simp [Mark]
    omega
  obtain ⟨map, hmap⟩ := leaves_in_finset A hmarks
  let mark := (Fintype.equivFin (Mark k b)).toEmbedding.trans map
  have hm (t : Mark k b) : mark t ∈ A := hmap _
  have hc : m ≤ (Finset.univ : Finset (Fin b → Bool)).card := by
    simpa [Fintype.card_fun] using hbits
  obtain ⟨code, _⟩ := leaves_in_finset (Finset.univ : Finset (Fin b → Bool)) hc
  let root := mark (.inl false)
  let barrier := mark (.inl true)
  let hub (i : Fin k) := mark (.inr (.inl i))
  have hind : ∀ u ∈ A, ∀ v ∈ A, ¬adj u v := by
    obtain ⟨w, hw⟩ := hsh A (Finset.Subset.refl _)
    exact fun u hu v hv => htri w u v ((hw u hu).mpr hu) ((hw v hv).mpr hv)
  have htrace (i : Fin k) (j : Option (Fin m)) :
      ∃ z, ∀ t : Mark k b, adj z (mark t) ↔ wanted code i j t := by
    let trace := A.filter fun v => ∃ t : Mark k b, mark t = v ∧ wanted code i j t
    obtain ⟨z, hz⟩ := hsh trace (Finset.filter_subset _ _)
    refine ⟨z, fun t => (hz _ (hm t)).trans ?_⟩
    constructor
    · intro h
      obtain ⟨t', he, ht'⟩ := (Finset.mem_filter.mp h).2
      exact (mark.injective he) ▸ ht'
    · intro ht
      exact Finset.mem_filter.mpr ⟨hm t, ⟨t, rfl, ht⟩⟩
  choose w hw using htrace
  have hwBarrier (i : Fin k) (j : Option (Fin m)) : adj (w i j) barrier :=
    (hw i j (.inl true)).mpr trivial
  have hwhub (i l : Fin k) (j : Option (Fin m)) : adj (w i j) (hub l) ↔ l = i :=
    hw i j (.inr (.inl l))
  have hwroot (i : Fin k) (j : Option (Fin m)) : adj (w i j) root ↔ j = none :=
    hw i j (.inl false)
  have hwhubNe (i l : Fin k) (j : Option (Fin m)) : w i j ≠ hub l :=
    fun he => hind _ (hm _) _ (hm _) (he ▸ hwBarrier i j)
  have hwNe {i l : Fin k} (hne : i ≠ l) (j j' : Option (Fin m)) : w i j ≠ w l j' := by
    intro h
    have he := (hwhub i i j).mpr rfl
    rw [h] at he
    exact hne ((hwhub l i j').mp he)
  have hhubNe {i l : Fin k} (hne : i ≠ l) : hub i ≠ hub l := by
    intro he
    apply hne
    have he' := mark.injective he
    injection he' with h
    injection h
  have hhubRoot (i : Fin k) : hub i ≠ root := by
    intro h
    cases mark.injective h
  let leaf (i : Fin k) : Fin m ↪ V := ⟨fun j => w i (some j), by
    intro j j' h
    change w i (some j) = w i (some j') at h
    apply code.injective
    funext c
    have hl := hw i (some j) (.inr (.inr c))
    have hr := hw i (some j') (.inr (.inr c))
    rw [h] at hl
    have he : code j c = true ↔ code j' c = true := hl.symm.trans hr
    cases h₁ : code j c <;> cases h₂ : code j' c <;> simp [h₁, h₂] at he ⊢⟩
  let B (i : Fin k) : RootedBranch adj root m :=
    rootedBranchFromVertices hsym hloop htri root (w i none) (hub i) (leaf i)
      (hsym ((hwroot i none).mpr rfl)) ((hwhub i i none).mpr rfl)
      (hhubRoot i) (hind _ (hm _) _ (hm _))
      (fun j => hsym ((hwhub i i (some j)).mpr rfl))
      (fun j he => Option.noConfusion ((hwroot i (some j)).mp (hsym he)))
  have hwAnti (i l : Fin k) (j j' : Option (Fin m)) : ¬adj (w i j) (w l j') :=
    htri barrier _ _ (hsym (hwBarrier i j)) (hsym (hwBarrier l j'))
  have hwHubAnti {i l : Fin k} (hne : i ≠ l) (j : Option (Fin m)) :
      ¬adj (w i j) (hub l) := fun he => hne ((hwhub i l j).mp he).symm
  have hseparate (i l : Fin k) (hne : i ≠ l) (v v' : BranchVertex m) :
      (B i).image v ≠ (B l).image v' ∧ ¬adj ((B i).image v) ((B l).image v') := by
    cases v <;> cases v'
    · exact ⟨hwNe hne _ _, hwAnti _ _ _ _⟩
    · exact ⟨hwhubNe _ _ _, hwHubAnti hne _⟩
    · exact ⟨hwNe hne _ _, hwAnti _ _ _ _⟩
    · exact ⟨(hwhubNe _ _ _).symm, fun he => hwHubAnti hne.symm _ (hsym he)⟩
    · exact ⟨hhubNe hne, hind _ (hm _) _ (hm _)⟩
    · exact ⟨(hwhubNe _ _ _).symm, fun he => hwHubAnti hne.symm _ (hsym he)⟩
    · exact ⟨hwNe hne _ _, hwAnti _ _ _ _⟩
    · exact ⟨hwhubNe _ _ _, hwHubAnti hne _⟩
    · exact ⟨hwNe hne _ _, hwAnti _ _ _ _⟩
  exact assemble_branches hsym hloop root B
    (fun i j hij v vv => (hseparate i j hij v vv).1)
    (fun i j hij v vv => (hseparate i j hij v vv).2)

end Shattering

end RadiusThree
