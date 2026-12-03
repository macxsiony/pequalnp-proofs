import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124919__k14_aux

namespace OneNotParam
namespace Table124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Bool → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, u, av => build k u av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k u (insert z av)) ∨
      (u = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k false (insert z av))

def live : ℕ → Bool → Finset α → Prop
  | 0, _, s => s = {goal}
  | k + 1, u, s => live k u s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k u (insert z rest)) ∨
      (u = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k false (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {u : Bool} {av : Finset α} (h : build bop uop goal k u av) (hle : k ≤ n) :
    build bop uop goal n u av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k : ℕ} {av : Finset α} (h : build bop uop goal k false av) :
    build bop uop goal k true av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · cases hf

theorem live_mono_u {k : ℕ} {s : Finset α} (h : live bop uop goal k false s) :
    live bop uop goal k true s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨hf, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ih tail⟩)
    · cases hf

theorem compress {k : ℕ} {u : Bool} {av : Finset α} (h : build bop uop goal k u av) :
    ∃ s ⊆ av, live bop uop goal k u s := by
  induction k generalizing u av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hu, a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro v hv
          rcases Finset.mem_insert.mp (ht hv) with rfl | ok
          · exact False.elim (hn hv)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro v hv; have hv' := Finset.mem_erase.mp hv
          exact (Finset.mem_insert.mp (ht hv'.2)).resolve_left hv'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · subst hu
      obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl (live_mono_u hrun)⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro v hv
          rcases Finset.mem_insert.mp (ht hv) with rfl | ok
          · exact False.elim (hn hv)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro v hv; have hv' := Finset.mem_erase.mp hv
          exact (Finset.mem_insert.mp (ht hv'.2)).resolve_left hv'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨rfl, a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal k u s) : s.card ≤ k + 1 := by
  induction k generalizing u s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨_, a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal (k + 1) u s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k u (insert z rest)) ∨
    (u = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k false (insert z rest)) := by
  induction k generalizing u s with
  | zero =>
    rcases h with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  | succ k ih =>
    rcases h with skip | h1 | h2
    · rcases ih skip with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
        ⟨hu, a, ha, z, hz, hout, rest, hs, tail⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨hu, a, ha, z, hz, hout, rest, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a) :
    ∀ {k : ℕ} {u : Bool} {s : Finset α}, live bop uop goal k u s → ∃ w ∈ s, D w := by
  intro k; induction k with
  | zero => intro _ s h; change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    intro u s h
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_separates0 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b) :
    ∀ {k : ℕ} {s : Finset α}, live bop uop goal k false s → ∃ w ∈ s, D w := by
  intro k; induction k with
  | zero => intro s h; change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    intro s h
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨hf, _⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · cases hf

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {u : Bool} {s : Finset α} (h : live bop uop goal k u s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing u s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem live_tight_u0 {k : ℕ} {u : Bool} {s : Finset α}
    (h : live bop uop goal k u s) (hc : s.card = k + 1) : live bop uop goal k false s := by
  induction k generalizing u s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, ih tail hcard'⟩)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

end Lists

section FastP

def P : ℕ := 324
def M60 : ℕ := ((((((68719476735 * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655)
def P60 : ℕ := ((((((68719476736 * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0)
def M2 : ℕ := (((((((((((((16777215 * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655)
def NGOAL : ℕ := (((((((((((((16777215 * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^48 + 281406257233920) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0) * 2^48 + 0)
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (u : Bool) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) u))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (d chkT chkS : Bool) (next1 next0 : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (call next0 c)
    (Bool.rec
      (Bool.rec (call next1 c) (Bool.rec false (call next1 c) (disjPair c)) chkS)
      (Bool.rec false (call next0 c) (Nat.beq (ncuts false c) M60))
      chkT)
    d

def uOne (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next0 c))
              (Nat.beq (Nat.lor (nsep false w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep false w2) base) (nsep false a)) M60))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep false a))) true
        (uOne maxNext sz next0 ws a (Nat.lor preCut (ncuts false post)) pre post))
    rest pre preCut

def uScan (maxNext : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux maxNext (len ws) next0 ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk d false (Nat.beq sz maxNext) next1 next0 c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next1 next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next1 next0 c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk d (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next1 next0 c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next1 next0 ws) ws [] 0

def stepF (u : Bool) (k1 : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) u
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next1 next0 ws)
           (uScan (Nat.succ k1) next0 ws))
      (Bool.rec false (bScan false (Nat.succ k1) next0 next0 ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt0 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (reach1 false)
    (fun k ih ws => stepF false (Nat.succ k) ih ih ws)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (reach1 true)
    (fun k ih ws => stepF true (Nat.succ k) ih (nopt0 k) ws)

def nopt : ℕ → Bool → List ℕ → Bool
  | 0, _, ws => isGoal ws
  | k + 1, false, ws => nopt0 k ws
  | k + 1, true, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (d chkT chkS : Bool) (c : List ℕ) : List (Bool × List ℕ) :=
  if !d then [(false, c)]
  else if chkT then (if Nat.beq (ncuts false c) M60 then [(false, c)] else [])
  else if chkS then (if disjPair c then [(true, c)] else [])
  else [(true, c)]

theorem callChk_eq (d chkT chkS : Bool) (next1 next0 : List ℕ → Bool) (c : List ℕ) :
    callChk d chkT chkS next1 next0 c = (keepChk d chkT chkS c).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases d <;> cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (Bool × List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk d false (Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk d (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk d (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (Bool × List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep false w) base) M60 then [(false, ins w r)] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.lor (Nat.lor (nsep false w) base) (nsep false a)) M60 then [(false, ins w (ins a r))] else [])
  else []

def uKids (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (Bool × List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne maxNext sz ws a (Nat.lor preCut (ncuts false post)) (pre.reverse ++ post) ++
      uKids maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep false a))

def kidsL (u : Bool) (k1 : ℕ) (ws : List ℕ) : List (Bool × List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !u || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids (Nat.succ k1) sz ws ws [] 0

lemma mem_ite_nil {α : Type} {p : α} {c : Bool} {l : List α} (h : p ∈ if c then l else []) : p ∈ l := by
  cases c <;> simp_all

lemma ite_any {α : Type} (c : Bool) (t : List α) (f : α → Bool) :
    (if c = true then t.any f else false) = (if c then t else []).any f := by
  cases c <;> simp

lemma ite_nest {α : Type} (c1 c2 : Bool) (t : List α) :
    (if c1 = true then if c2 = true then t else [] else []) = (if c1 && c2 then t else []) := by
  cases c1 <;> cases c2 <;> rfl

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next1 next0 ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any
        (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  unfold bOne kidsBOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq, rOf]
  cases isFresh w ws
  · rfl
  · simp only [↓reduceIte, List.any_append, ite_any, ite_nest, Bool.or_assoc]

theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next1 next0 ws a b sa sb base pre mid post =
      ((kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.land a b) ++
        kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) (Nat.lor a b)).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2)) := by
  unfold bPair
  rw [orB_eq, List.any_append, bOne_eq, bOne_eq]

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ post mid midCut,
      innerAux d (bPair d maxNext sz next1 next0 ws) a sa pre preCut post mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut post mid midCut).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  intro post; induction post with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next1 next0 ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next1 next0 ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih, bPair_eq]; simp only [innerKids, List.any_append, List.append_assoc]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next1 next0 ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any
          (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next1 next0 ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next1 next0 ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any (fun p => bif p.1 then next1 p.2 else next0 p.2) <;> simp

theorem uOne_eq (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne maxNext sz next0 ws a base pre post =
      (kidsUOne maxNext sz ws a base (pre.reverse ++ post)).any (fun p => next0 p.2) := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, call_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep false (nneg a)) base) M60 <;>
    cases Nat.ble (Nat.succ sz) maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep false (nneg a)) base) (nsep false a)) M60 <;> simp

theorem uAux_eq (maxNext sz : ℕ) (next0 : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux maxNext sz next0 ws rem pre preCut =
        (uKids maxNext sz ws rem pre preCut).any (fun p => next0 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux maxNext sz next0 ws post (a :: pre) (Nat.lor preCut (nsep false a))) true
      (uOne maxNext sz next0 ws a (Nat.lor preCut (ncuts false post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne maxNext sz ws a (Nat.lor preCut (ncuts false post)) (pre.reverse ++ post)).any (fun p => next0 p.2) <;> simp

lemma kidsUOne_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) :
    ∀ p ∈ kidsUOne maxNext sz ws a base r, p.1 = false := by
  intro p hp; unfold kidsUOne at hp
  cases hfr : isFresh (nneg a) ws
  · simp [hfr] at hp
  · simp only [hfr, ↓reduceIte, List.mem_append] at hp
    rcases hp with h | h
    · exact (by simpa using mem_ite_nil h : p = (false, ins (nneg a) r)) ▸ rfl
    · exact (by simpa using mem_ite_nil h : p = (false, ins (nneg a) (ins a r))) ▸ rfl

lemma uKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut p, p ∈ uKids maxNext sz ws rem pre preCut → p.1 = false := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [uKids] at hp
  | cons a post ih =>
    intro pre preCut p hp
    simp only [uKids, List.mem_append] at hp
    rcases hp with h | h
    · exact kidsUOne_false_fst _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma uKids_false (maxNext sz : ℕ) (ws : List ℕ) (next1 next0 : List ℕ → Bool)
    (rem pre : List ℕ) (preCut : ℕ) :
    (uKids maxNext sz ws rem pre preCut).any (fun p => next0 p.2) =
      (uKids maxNext sz ws rem pre preCut).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [uKids_false_fst _ _ _ _ _ _ p hp]; exact hval
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [uKids_false_fst _ _ _ _ _ _ p hp] at hval; exact hval

lemma keepChk_false_fst (chkT chkS : Bool) (c : List ℕ) :
    ∀ p ∈ keepChk false chkT chkS c, p.1 = false := by
  intro p hp; unfold keepChk at hp; simp at hp; subst hp; rfl

lemma kidsBOne_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) :
    ∀ p ∈ kidsBOne false maxNext sz ws a b sa sb base r w, p.1 = false := by
  intro p hp; unfold kidsBOne at hp
  cases hfr : isFresh w ws
  · simp [hfr] at hp
  · simp only [hfr, ↓reduceIte, List.mem_append] at hp
    rcases hp with ((h | h) | h) | h
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)
    · exact keepChk_false_fst _ _ _ p (mem_ite_nil h)

lemma innerKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ post mid midCut p, p ∈ innerKids false maxNext sz ws a sa pre preCut post mid midCut → p.1 = false := by
  intro post; induction post with
  | nil => intro _ _ p hp; simp [innerKids] at hp
  | cons b post ih =>
    intro mid midCut p hp
    simp only [innerKids, List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact kidsBOne_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact kidsBOne_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma outerKids_false_fst (maxNext sz : ℕ) (ws : List ℕ) :
    ∀ rem pre preCut p, p ∈ outerKids false maxNext sz ws rem pre preCut → p.1 = false := by
  intro rem; induction rem with
  | nil => intro _ _ p hp; simp [outerKids] at hp
  | cons a rest ih =>
    intro pre preCut p hp
    simp only [outerKids, List.mem_append] at hp
    rcases hp with h | h
    · exact innerKids_false_fst _ _ _ _ _ _ _ _ _ _ p h
    · exact ih _ _ p h

lemma outerKids_false_any (maxNext sz : ℕ) (ws : List ℕ) (next1 next0 : List ℕ → Bool)
    (rem pre : List ℕ) (preCut : ℕ) :
    (outerKids false maxNext sz ws rem pre preCut).any (fun p => next0 p.2) =
      (outerKids false maxNext sz ws rem pre preCut).any (fun p => bif p.1 then next1 p.2 else next0 p.2) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [outerKids_false_fst _ _ _ _ _ _ p hp]; exact hval
  · rintro ⟨p, hp, hval⟩
    refine ⟨p, hp, ?_⟩
    rw [outerKids_false_fst _ _ _ _ _ _ p hp] at hval; exact hval

theorem stepF_eq (u : Bool) (k1 : ℕ) (next1 next0 : List ℕ → Bool) (ws : List ℕ) :
    stepF u k1 next1 next0 ws = ((ws == [M60]) || (kidsL u k1 ws).any (fun p => bif p.1 then next1 p.2 else next0 p.2)) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases u <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60
  · rfl
  · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _
  · rfl
  · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.any_append]
    congr 1; exact uKids_false _ _ _ _ _ _ _ _
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.any_append]
    congr 1; exact uKids_false _ _ _ _ _ _ _ _
  · rfl
  · simp only [Bool.not_true, Bool.false_or, ↓reduceIte, Bool.cond_self]; exact outerKids_false_any _ _ _ _ _ _ _ _

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  have hr1 : r < 2 * P := by omega
  have hr2 : P + r < 2 * P := by omega
  revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
  cases a.testBit r <;> cases a.testBit (P + r) <;> simp

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (h : live bopP uopP M60 k u ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k u ws.toFinset) (hc : u = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with rfl | hc
    · obtain ⟨w, hw, hd⟩ := live_separates0 (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k u (s : Finset ℕ), live bopP uopP M60 k u s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro _ s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro u s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨_, a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih u (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz.1
      refine ⟨rest, {a}, fun u hu => by simp [hu], by simp, Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, by simp, ?_⟩
        rw [testBit_nsepA]; have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        have hxor := congrArg (fun n => n.testBit r) hzeq
        have hxor2 := congrArg (fun n => n.testBit (P + r)) hzeq
        rw [Nat.testBit_xor, testBit_M2] at hxor hxor2
        simp only [hr1, hr2, decide_true, Bool.true_xor] at hxor hxor2
        rw [hxor] at hd; rw [hxor2] at hd
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]; have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hn R S r0 sA hR hS hdisj hcov hhi
    have hne_nr : w ∉ rest := (List.nodup_cons.mp hn).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hn).2
    have hsub_er : ∀ (T : Finset ℕ), T ⊆ (w :: rest).toFinset → T.erase w ⊆ rest.toFinset := by
      intro T hT u hu
      have hu' := Finset.mem_erase.mp hu
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hT hu'.2))).resolve_left hu'.1)
    have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
      intro r hr; refine ⟨?_, (hhi r hr).2⟩
      rw [lor_eq, Nat.testBit_lor, (hhi r hr).1, testBit_nsep0]
      have : ¬ r < P := by omega
      simp [this]
    have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
      intro r hr; refine ⟨(hhi r hr).1, ?_⟩
      rw [lor_eq, Nat.testBit_lor, (hhi r hr).2, testBit_nsepA]
      have : ¬ r < P := by omega
      simp [this]
    have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
      intro hwS r hr
      rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
      · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
      · right; left; exact h2
      · by_cases huw : u = w
        · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
        · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
      · right; right; right; exact ⟨u, hu, huA⟩
    have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
        (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
      intro hwR r hr
      rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
      · left; exact h1
      · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
      · right; right; left; exact ⟨u, hu, hu0⟩
      · by_cases huw : u = w
        · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
        · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
    dsimp only [disjPairGo]
    rw [frcT_eq, frcT_eq, frcT_eq, brec, frc_eq, frc_eq]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k u ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k u ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 u ws.toFinset) : reach1 u ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨rfl, a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    simp only [uopP, Finset.mem_filter, Finset.mem_singleton] at hz
    have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
    subst hae
    have := singleton_list hn hs'; subst this; simp [reach1, orB_eq]

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : Bool × List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : Bool × List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : Bool × List ℕ),
      c ∈ kidsUOne maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts false l0)) (ncuts false post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep false y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have hbm : ws.contains w = false := by
    cases h : ws.contains w
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  unfold isFresh; rw [hb0, hb1, memN_eq, hbm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_lor, testBit_ncuts]
  cases ncuts_w : (nsep d w).testBit r
  · rw [Bool.false_or, Bool.eq_iff_iff]
    simp only [List.any_eq_true, mem_ins]
    constructor
    · rintro ⟨x, hx, hxr⟩; rcases hx with rfl | hx
      · simp [ncuts_w] at hxr
      · exact ⟨x, hx, hxr⟩
    · rintro ⟨x, hx, hxr⟩; exact ⟨x, Or.inr hx, hxr⟩
  · simp only [Bool.true_or]
    rw [List.any_eq_true]; exact ⟨w, by simp [mem_ins], ncuts_w⟩

lemma step_kidsL {k : ℕ} {u : Bool} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 (k + 2) u ws.toFinset) (hne : ws ≠ [M60]) :
    ∃ p ∈ kidsL u (k + 1) ws, p.2.Nodup ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
  have h1 := first_live h
  rcases h1 with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨rfl, a, ha, z, hz, hout, rest, hs, tail⟩
  · exfalso; exact hne (singleton_list hn h0)
  · have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ c : List ℕ, c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        (d = true → u = true) →
        (d = true ∨ u = false ∨ rest.card = k + 1) →
        ∃ p ∈ outerKids d (k + 2) ws.length ws ws [] 0,
          p.2.Nodup ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
      intro d a b l0 l1 post hws hs' hz' hcut_fn hud hd_ok
      have hzprop := (Finset.mem_filter.mp hz').2
      have hzr : z ∉ rest := fun hm => hout (by rw [hs']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have htcard := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at htcard
      have hle : ws.length ≤ k + 3 := by
        rw [← List.toFinset_card_of_nodup hn, hs']
        have h1 := Finset.card_insert_le a (insert b rest)
        have h2 := Finset.card_insert_le b rest
        omega
      have hfr : isFresh z ws = true := isFresh_true hzprop.1 hzprop.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: (b :: r)) := by
        rw [hws]
        have h1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have h2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simp only [← List.append_assoc]; exact List.perm_middle
        exact h1.trans (h2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (by simp [hm])
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, lor_eq, Nat.or_assoc]
      have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp habr).1 (by simp [h])
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hs']
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hna : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hnb : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hna
          · exact absurd h2 hnb
          · exact ⟨hr, hna, hnb⟩
        · rintro ⟨hv, hna, hnb⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hna
          · exact absurd h2 hnb
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          (kept = r ∨ (ws.length ≤ k + 2 ∧ kept = ins a r) ∨
           (ws.length ≤ k + 2 ∧ kept = ins b r) ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a (ins b r))) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd1 := ins_nodup hb_nr hr_nd
          have ha_n2 : a ∉ ins b r := by simp [mem_ins, hab_ne, ha_nr]
          have hnd2 := ins_nodup ha_n2 hnd1
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd2, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd2, hfs, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
        · have hnd := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
        · have hnd := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all, Or.inl rfl⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) u c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_fn c hnc hfc
      have hlive0_chk : ∀ chkT : Bool, (d = true → chkT = true → c.length = k + 2) →
          live bopP uopP M60 (k + 1) (if !d || chkT then false else u) c.toFinset := by
        intro chkT hT
        cases d
        · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
          rcases hd_ok with h1 | rfl | hrc
          · cases h1
          · exact hlive_c
          · have hc_card : c.toFinset.card = k + 2 := by rw [hfc, Finset.card_insert_of_notMem hzr]; omega
            exact live_tight_u0 hlive_c hc_card
        · cases chkT
          · simp; exact hlive_c
          · simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
            have hcl : c.length = k + 2 := hT rfl rfl
            have hc_card : c.toFinset.card = k + 2 := by rw [List.toFinset_card_of_nodup hnc, hcl]
            exact live_tight_u0 hlive_c hc_card
      have hmem_chk : ∀ chkT chkS : Bool,
          (d = true → chkT = true → c.length = k + 2) →
          (d = true → chkS = true → c.length = k + 1) →
          ∃ p ∈ keepChk d chkT chkS c, p.2 = c ∧
            live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
        intro chkT chkS hT hS
        unfold keepChk
        cases d
        · exact ⟨(false, c), by simp, rfl, hlive0_chk chkT hT⟩
        · have hu1 : u = true := hud rfl
          subst hu1
          cases chkT
          · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
            cases chkS
            · exact ⟨(true, c), by simp, rfl, hlive_c⟩
            · have hd := disjPair_of_live hnc hlive_c (hS rfl rfl)
              exact ⟨(true, c), by simp [hd], rfl, hlive_c⟩
          · have hcl : c.length = k + 2 := hT rfl rfl
            have h0 := ncuts0_of_live hnc hlive_c (Or.inr hcl)
            refine ⟨(false, c), by simp [h0], rfl, ?_⟩
            simpa using hlive0_chk true hT
      have hbin : ∃ p ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z,
          p.2 = c ∧ live bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
        unfold kidsBOne; simp only [hfr, ↓reduceIte]
        rcases hform with rfl | ⟨hkeep, rfl⟩ | ⟨hkeep, rfl⟩ | ⟨hkeep, rfl⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hle, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk false (Nat.beq ws.length (k + 2)) (by simp)
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
            (fun _ h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_left _ (List.mem_append_right _ ?_), hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
        · have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
          obtain ⟨p, hp, hpe, hpl⟩ := hmem_chk (Nat.beq (Nat.succ ws.length) (k + 2)) (Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun _ h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
            (fun _ h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          refine ⟨p, List.mem_append_right _ ?_, hpe, hpl⟩
          simp only [hcond, ↓reduceIte]; exact hp
      obtain ⟨p, hpbin, hpe, hpl⟩ := hbin
      have hmem : p ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : p ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post p
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hpbin
          · exact Or.inr hpbin
        rwa [← hws] at htmp
      exact ⟨p, hmem, hpe ▸ hnc, hpl⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hrc_or : u = false ∨ rest.card = k + 1 := by
        rcases htight with rfl | hlen
        · exact Or.inl rfl
        · right
          have hzr : z ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
          have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
          have hwc : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          omega
      have hcut_child : ∀ c : List ℕ, c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) u c.toFinset := hfc ▸ tail
        rcases hrc_or with rfl | hrc
        · exact ncuts0_of_live hnc hlc (Or.inl rfl)
        · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
          have hcl : c.length = k + 2 := by rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hcl)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child (by simp) (Or.inr hrc_or)
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child (by simp) (Or.inr hrc_or)
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨p, hp, hnp, hlp⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
          (fun _ => by cases u <;> simp at htight; rfl) (Or.inl rfl)
        exact ⟨p, List.mem_append_left _ hp, hnp, hlp⟩
      · obtain ⟨p, hp, hnp, hlp⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
          (fun _ => by cases u <;> simp at htight; rfl) (Or.inl rfl)
        exact ⟨p, List.mem_append_left _ hp, hnp, hlp⟩
  · have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      simpa [uopP] using hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
      simp [r, ncuts_append, lor_eq]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) false c.toFinset := hfc ▸ tail
    have hcut : ncuts false c = M60 := ncuts0_of_live hnc hlive_c (Or.inl rfl)
    have hun : (false, c) ∈ kidsUOne (k + 2) ws.length ws a (ncuts false r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep false (M2 ^^^ a) ||| ncuts false r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep false (M2 ^^^ a)) (ncuts false r)) M60) = true := by
          simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]; exact List.mem_singleton_self _
      · right
        have hq : (nsep false (M2 ^^^ a) ||| ncuts false r) ||| nsep false a = M60 := by
          have hc' : nsep false (M2 ^^^ a) ||| (nsep false a ||| ncuts false r) = M60 := by simpa [c, ncuts_ins] using hcut
          rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_lor]; cases (nsep false (M2 ^^^ a)).testBit i <;> cases (ncuts false r).testBit i <;> cases (nsep false a).testBit i <;> rfl
        have hcond : (Nat.ble (Nat.succ ws.length) (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep false (M2 ^^^ a)) (ncuts false r)) (nsep false a)) M60) = true := by
          simp [Nat.ble_eq, Nat.beq_eq, lor_eq, hkeep, hq]
        simp only [hcond, ↓reduceIte]; exact List.mem_singleton_self _
    have hmem_un : (false, c) ∈ uKids (k + 2) ws.length ws ws [] 0 := by
      have htmp : (false, c) ∈ uKids (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post (false, c); rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(false, c), List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (u : Bool) (ws : List ℕ), ws.Nodup → live bopP uopP M60 k u ws.toFinset →
    nopt k u ws = true := by
  intro k; induction k with
  | zero => intro u ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun u ws hn h => by cases u <;> exact reach1_complete hn h
    | succ k =>
      intro u ws hn h
      have hst : nopt (k + 2) u ws = stepF u (k + 1) (nopt (k + 1) true) (nopt (k + 1) false) ws := by
        cases u <;> rfl
      rw [hst, stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨⟨fst, snd⟩, hp, hnp, hlp⟩ := step_kidsL hn h hg
        refine ⟨(fst, snd), hp, ?_⟩
        cases fst <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact ih false snd hnp hlp
        · exact ih true snd hnp hlp

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

end CircP
end Table124760
namespace Projection124760
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q u (insert (a ^^^ m) S) → Sol R m T (q + 1) (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q u (insert (op d a b) S) → Sol R m T (q + 1) u S
lemma Sol.mono {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → Sol R m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, u' = v + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) hu (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q u S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) : Sol Z0 m T q u S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k t (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q u : ℕ} {S : Set ℕ} (h : Sol R m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop :=
  Live R m T k t S ∧ ∀ q < k, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)
lemma Un.sol {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) (u + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q u (C m S')) :
    Sol Z0 m T (q + 1) u (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) (u + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq u hu hs => hm (q + 1) (by omega) u hu (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t + 1, ¬ Sol Z0 m T q u (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega) t (by omega)
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ∀ u ≤ t, ¬ Sol Z0 m T q u (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega) t le_rfl
  refine hl.sol.mono le_rfl le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q u (C n (Im n S'))) : Sol Z0 n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, q + (S.filter (Cst n)).card ≤ k ∧ u ≤ t ∧ Sol Z0 n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, ?_, le_rfl, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, u, hq, hu', hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, u, ?_, by omega, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, u + 1, ?_, by omega, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, u, hq, hu', hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, u, ?_, hu', hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, u, ?_, hu', hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, u, ?_, hu', hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, u, hq, hu, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) u hu hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
abbrev notCountList (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length (notCountList gs) S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : notCountList gs ≤ notCountList (g :: gs) → gv m w g ∈ S →
        Sol Z0 m T (g :: gs).length (notCountList (g :: gs)) S := fun hnc h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) hnc subset_rfl
    have go : Sol Z0 m T gs.length (notCountList gs) (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnc_eq : notCountList ({ op := GateOp.and, inputs := l } :: gs) = notCountList gs := by
        unfold notCountList PEqualNP.NotBracket.notCount; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (hnc_eq ▸ le_rfl) hm
      | [i] => exact stay (hnc_eq ▸ le_rfl) (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · have hnc_eq : notCountList ({ op := GateOp.or, inputs := l } :: gs) = notCountList gs := by
        unfold notCountList PEqualNP.NotBracket.notCount; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (hnc_eq ▸ le_rfl) h0
      | [i] => exact stay (hnc_eq ▸ le_rfl) (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · have hnc_eq : notCountList ({ op := GateOp.not, inputs := l } :: gs) = notCountList gs + 1 := by
        unfold notCountList PEqualNP.NotBracket.notCount
        simp only [List.filter_cons]; rfl
      rw [hnc_eq]
      match l with
      | [] => exact stay (by omega) hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

end Projection124760

namespace Projection124760
open Table124760
abbrev Available (A : Finset Nat) (x : Nat) := x = 0 ∨ x = M2 ∨ x ∈ A

lemma stepBinary {A : Finset Nat} {a b : Nat} (d : Bool)
    (ha : Available A a) (hb : Available A b)
    (ca : a &&& M2 = a) (cb : b &&& M2 = b) :
    Available A (op d a b) ∨ (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ op d a b ∈ bopP x y) := by
  by_cases c : Available A (op d a b)
  · exact Or.inl c
  have fa : a ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) ca
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : a.testBit i <;> cases u : M2.testBit i <;> simp_all
  have fb : b ||| M2 = M2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x : Nat => x.testBit i) cb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases v : b.testBit i <;> cases u : M2.testBit i <;> simp_all
  have pair : a ∈ A ∧ b ∈ A := by
    constructor
    · rcases ha with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · rw [Nat.and_comm] at cb; rw [Nat.or_comm] at fb
        cases d <;> simp [op,Available,cb,fb] at c <;> tauto
      · exact h
    · rcases hb with rfl | rfl | h
      · cases d <;> simp [op,Available] at c <;> tauto
      · cases d <;> simp [op,Available,ca,fa] at c <;> tauto
      · exact h
  have ne : a ≠ b := by rintro rfl; rw [op_self] at c; exact c ha
  have z0 : op d a b ≠ 0 := fun h => c (Or.inl h)
  have z1 : op d a b ≠ M2 := fun h => c (Or.inr (Or.inl h))
  refine Or.inr ⟨a,pair.1,b,pair.2,ne,?_⟩
  cases d <;> simp [op,bopP] at z0 z1 ⊢ <;> tauto

lemma stepNot {A : Finset Nat} {a : Nat} (ha : Available A a) :
    Available A (a ^^^ M2) ∨ ∃ x ∈ A, a ^^^ M2 ∈ uopP x := by
  by_cases c : Available A (a ^^^ M2)
  · exact Or.inl c
  right
  rcases ha with rfl | rfl | ha
  · exact False.elim (c (Or.inr (Or.inl (by simp))))
  · exact False.elim (c (Or.inl (by simp)))
  refine ⟨a, ha, ?_⟩
  have h0 : a ^^^ M2 ≠ 0 := fun h => c (Or.inl h)
  have h1 : a ^^^ M2 ≠ M2 := fun h => c (Or.inr (Or.inl h))
  simp only [uopP, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨Nat.xor_comm _ _,h0,h1⟩

lemma packBuild {f : Nat → Nat} {m T : Nat} (goal : f T = M60)
    (neg : ∀ a, f (a ^^^ m) = (f a ^^^ M2))
    (bin : ∀ d a b, f (op d a b) = op d (f a) (f b))
    (bound : ∀ a, f a &&& M2 = f a)
    {q t : Nat} {S : Set Nat} (hs : Sol Z0 m T q t S) :
    ∀ {u : Bool}, t ≤ (bif u then 1 else 0) →
    ∀ A : Finset Nat, (∀ a ∈ S, Available A (f a)) → build bopP uopP M60 q u A := by
  induction hs with
  | done h => intro u _ A ha; have hh := ha _ h; rw [goal] at hh
              rcases hh with h | h | h
              · exact False.elim (hM60_proper.1 h)
              · exact False.elim (hM60_proper.2 h)
              · exact build_mono (k := 0) h (Nat.zero_le _)
  | @un q t S a ha tail ih =>
    intro u htu A hav
    have hu : u = true := by cases u <;> simp at htu <;> rfl
    subst hu
    have ht0 : t ≤ (bif false then 1 else 0) := by simpa using htu
    have st := stepNot (hav a ha)
    rw [← neg] at st
    rcases st with base | ⟨x,hx,h⟩
    · exact Or.inl (build_mono_u (ih ht0 A (fun w hw => hw.elim (fun e => e ▸ base) (hav w))))
    · refine Or.inr (Or.inr ⟨rfl, x,hx,_,h,ih ht0 _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]
  | @bi q t S d a b ha hb _ tail ih =>
    intro u htu A hav
    have st := stepBinary d (hav a ha) (hav b hb) (bound a) (bound b)
    rw [← bin] at st
    rcases st with base | ⟨x,hx,y,hy,ne,h⟩
    · exact Or.inl (ih htu A (fun w hw => hw.elim (fun e => e ▸ base) (hav w)))
    · refine Or.inr (Or.inl ⟨x,hx,y,hy,ne,_,h,ih htu _ ?_⟩)
      intro w hw; rcases hw with rfl | hw
      · exact Or.inr (Or.inr (by simp))
      · rcases hav w hw with h | h | h <;> simp [Available, *]

def pack (rows : List Nat) (x : Nat) : Nat := enc (rows.map (fun k => x.testBit k))

lemma pack_bit (rows : List Nat) (x i : Nat) : (pack rows x).testBit i =
    ((rows[i]?).map (fun k => x.testBit k)).getD false := by
  simp [pack, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]

lemma pack_zero (rows : List Nat) : pack rows 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pack_bit]; cases rows[i]? <;> simp

lemma pack_xor (rows : List Nat) (a b : Nat) : pack rows (a ^^^ b) = pack rows a ^^^ pack rows b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, pack_bit, pack_bit, pack_bit]
  cases rows[i]? <;> simp

lemma pack_op (rows : List Nat) (d : Bool) (a b : Nat) : pack rows (op d a b) = op d (pack rows a) (pack rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [op_bit, pack_bit, pack_bit, pack_bit]
  cases d <;> cases rows[i]? <;> simp [op]

lemma pack_bound (rows : List Nat) (len : rows.length = 648) (x : Nat) :
    pack rows x &&& M2 = pack rows x := by
  apply Nat.eq_of_testBit_eq; intro i
  have mask : M2 = 2^648-1 := by decide +kernel
  rw [Nat.testBit_and, mask, Nat.testBit_two_pow_sub_one, pack_bit]
  by_cases h : i < 648
  · simp [h]
  · rw [List.getElem?_eq_none (by omega)]; simp

lemma projectedBuild {rows : List Nat} (hlen : rows.length = 648)
    {m T : Nat} (hm : pack rows m = M2) (ht : pack rows T = M60)
    {S : Set Nat} {q t : Nat} (hs : Sol Z0 m T q t S) (ht1 : t ≤ 1)
    (A : Finset Nat) (hav : ∀ a ∈ S, Available A (pack rows a)) : build bopP uopP M60 q true A :=
  packBuild ht (fun a => by rw [pack_xor, hm]) (pack_op rows) (pack_bound rows hlen) hs (u := true) (by simpa using ht1) A hav

def rootAt (fuel : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (fuel + 1) &&
    Nat.beq (ncuts (!Nat.beq l.length (fuel + 1)) l) M60 &&
    (if Nat.beq l.length fuel then disjPair l else true)

def checkedBank (fuel : Nat) (xs : List Nat) := (xs.sublists.filter (rootAt fuel)).all (fun l => !nopt fuel true l)

lemma noBuild {k : Nat} {xs : List Nat} (hnd : xs.Nodup) (hc : checkedBank k xs = true)
    (hb : build bopP uopP M60 k true xs.toFinset) : False := by
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := xs.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k true l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : rootAt k l = true := by
    unfold rootAt
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hlen : Nat.beq l.length (k + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hlive'
      · simp only [Bool.not_true]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h
      · rfl
  have hl_root : l ∈ xs.sublists.filter (rootAt k) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have no := List.all_eq_true.mp hc l hl_root
  rw [nopt_complete k true l hl_nd hlive'] at no
  contradiction

end Projection124760

namespace Projection124760
open Table124760
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

lemma Sol.agrees {q u m T : Nat} {S : Set Nat} (h : Sol Z0 m T q u S)
    (i j : Nat) (hm : m.testBit i = m.testBit j) :
    (∀ a ∈ S, a.testBit i = a.testBit j) → T.testBit i = T.testBit j := by
  induction h with
  | done h => exact fun hs => hs _ h
  | un ha _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [Nat.testBit_xor, hs _ ha, hm]
    · exact hs a h
  | bi ha hb _ _ ih =>
    intro hs; apply ih
    rintro a (rfl | h)
    · simp [op_bit, hs _ ha, hs _ hb]
    · exact hs a h

lemma rootCases {cap q u : Nat} (m T : Nat) (roots : List Nat) (vp : List (Nat × Nat))
    (hq : q ≤ cap) (hu : u ≤ 1)
    (hmT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m)
    (hstock : ∀ x ∈ roots, x &&& m = x)
    (hvp : ∀ p ∈ vp, m.testBit p.1 = m.testBit p.2 ∧ T.testBit p.1 ≠ T.testBit p.2)
    (h : Sol Z0 m T q u (C m (roots.toFinset : Set Nat)))
    (close : ∀ l ∈ roots.sublists.filter (fun l => vp.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))),
      ∀ k ≤ cap, ∀ t ≤ 1, ¬ Min Z0 m T k t l.toFinset) : False := by
  classical
  let W : Set Nat := roots.toFinset
  have hex : ∃ q, Sol Z0 m T q 1 (C m W) := ⟨q, h.mono le_rfl hu subset_rfl⟩
  obtain ⟨k,hk,t,ht1,S,hS,live⟩ := (Nat.find_spec hex).live
  have le : k ≤ cap := le_trans hk ((Nat.find_min' hex (h.mono le_rfl hu subset_rfl)).trans hq)
  have hc : C m (S : Set Nat) ⊆ C m W := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 m T k t S :=
    ⟨live,fun q' hq' u' hu' hs => Nat.find_min hex (lt_of_lt_of_le hq' hk) (hs.mono le_rfl (hu'.trans ht1) hc)⟩
  have bounded : ∀ x ∈ S, x &&& m = x := by
    intro x hx
    rcases hS hx with a | b
    · exact hstock x (List.mem_toFinset.mp a)
    · rcases b with rfl | b
      · simp
      · have eq : x = m := b
        simp [eq]
  obtain ⟨no0,no1⟩ := hm.proper hmT hT0 hT1 bounded
  let l := roots.filter (fun x => decide (x ∈ S))
  have eq : l.toFinset = S := by
    ext x; change x ∈ (roots.filter _).toFinset ↔ _
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    rcases hS hx with a | b
    · exact List.mem_toFinset.mp a
    · rcases b with rfl | b
      · exact False.elim (no0 hx)
      · have eq : x = m := b
        exact False.elim (no1 (eq ▸ hx))
  have ok : (vp.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    by_contra! hbad
    have same : ∀ w ∈ l, w.testBit p.1 = w.testBit p.2 := by
      simpa using hbad
    apply (hvp p hp).2
    exact live.sol.agrees _ _ (hvp p hp).1 (fun a ha => same a (List.mem_toFinset.mp (eq ▸ ha)))
  exact close l (List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,ok⟩) k le t ht1 (eq ▸ hm)

def rectRows (os zs : List Nat) : List Nat :=
  let core := (os.flatMap fun o => zs.map fun z => o).take 324
  let core2 := (os.flatMap fun o => zs).take 324
  core ++ List.replicate (324 - core.length) (os.headD 0) ++
  core2 ++ List.replicate (324 - core2.length) (zs.headD 0)

lemma pack_inj_mask (rows : List Nat) (m : Nat) (cover : ∀ i, m.testBit i = true → i ∈ rows)
    {x y : Nat} (hx : x &&& m = x) (hy : y &&& m = y) (eq : pack rows x = pack rows y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases h : m.testBit i with
  | false =>
    have u := congrArg (fun z : Nat => z.testBit i) hx
    have v := congrArg (fun z : Nat => z.testBit i) hy
    simp [Nat.testBit_and, h] at u v
    exact u.trans v.symm
  | true =>
    obtain ⟨j, hj, hij⟩ := List.getElem_of_mem (cover i h)
    have z := congrArg (fun z : Nat => z.testBit j) eq
    simpa [pack_bit, List.getElem?_eq_getElem hj, hij] using z

lemma maskCover36 {m : Nat} (rows : List Nat) (mb : m < 2^36)
    (checked : ∀ i : Fin 36, m.testBit i.val = true → i.val ∈ rows) :
    ∀ i : Nat, m.testBit i = true → i ∈ rows := by
  intro i hi
  by_cases sm : i < 36
  · exact checked ⟨i, sm⟩ hi
  · have le : 2^36 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (mb.trans_le le)] at hi

end Projection124760
end OneNotParam


def phalf (v : Nat) : Nat :=
  if v % 2 = 0 then v / 2 else OneNotParam.Table124760.M60 ^^^ (v / 2)
def pword (lo hi : Nat) : Nat := phalf lo ||| (phalf hi <<< 324)

namespace FastRectangle

open OneNotParam.Table124760 OneNotParam.Projection124760

theorem nilPack (w : Nat) : pack [] w = 0 := rfl
theorem consPack (i : Nat) (xs : List Nat) (w : Nat) :
    pack (i::xs) w = (w.testBit i).toNat + 2 * pack xs w := rfl

theorem concat (xs ys : List Nat) (w : Nat) :
    pack (xs++ys) w = pack xs w + 2^xs.length * pack ys w := by
  induction xs with
  | nil => simp [nilPack]
  | cons x xs ih =>
    simp only [List.cons_append,consPack,ih,List.length_cons,pow_succ]
    ring

def fill (n : Nat) (bit : Bool) : Nat := if bit then 2^n-1 else 0

theorem fillPack (n i w : Nat) : pack (List.replicate n i) w = fill n (w.testBit i) := by
  induction n with
  | zero => simp [nilPack,fill]
  | succ n ih =>
    rw [List.replicate_succ,consPack,ih]
    have h : 0 < 2^n := Nat.two_pow_pos n
    cases w.testBit i <;> simp [fill,pow_succ]
    omega

def positive (step : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if w.testBit x then step-1 else 0) + step * positive step w xs

def copies (step word : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => word + step * copies step word n

theorem posPack (xs ys : List Nat) (w : Nat) :
    pack (xs.flatMap (fun o => ys.map (fun _ => o))) w = positive (2^ys.length) w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,concat,ih,List.map_const',fillPack,List.length_replicate]
    rfl

theorem negPack (xs ys : List Nat) (w : Nat) :
    pack (xs.flatMap (fun _ => ys)) w = copies (2^ys.length) (pack ys w) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,concat,ih]; rfl

theorem posLength (xs ys : List Nat) :
    (xs.flatMap (fun o => ys.map (fun _ => o))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem negLength (xs ys : List Nat) :
    (xs.flatMap (fun _ => ys)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem rowLen (xs ys : List Nat) : (rectRows xs ys).length = 648 := by
  simp only [rectRows,List.length_append,List.length_replicate,List.length_take,posLength,negLength]
  omega

def value (xs ys : List Nat) (w : Nat) :=
  let a := xs.length
  let b := ys.length
  let n := a*b
  if n ≤ 324 then
    (positive (2^b) w xs + 2^n * fill (324-n) (w.testBit (xs.headD 0))) +
    2^324 * (copies (2^b) (pack ys w) a + 2^n * fill (324-n) (w.testBit (ys.headD 0)))
  else pack (rectRows xs ys) w

theorem packed (xs ys : List Nat) (w : Nat) : pack (rectRows xs ys) w = value xs ys w := by
  unfold value
  dsimp only
  split
  next h =>
    have hp : (xs.flatMap (fun o => ys.map (fun _ => o))).length ≤ 324 := (posLength xs ys) ▸ h
    have hn : (xs.flatMap (fun _ => ys)).length ≤ 324 := (negLength xs ys) ▸ h
    simp only [rectRows,List.take_of_length_le hp,List.take_of_length_le hn,posLength,negLength,
      List.append_assoc]
    rw [concat, posLength,posPack,concat,List.length_replicate,fillPack,concat,negLength,negPack,fillPack]
    have e : 2^(xs.length*ys.length) * 2^(324-(xs.length*ys.length)) = (2:Nat)^324 := by
      rw [← pow_add]; congr 1; omega
    rw [← e]
    ring
  next => rfl

end FastRectangle

namespace ChainWide

open OneNotParam.Table124760
open OneNotParam.Projection124760

def ord (p q x : Nat) := x.testBit p = true → x.testBit q = true

theorem ord_bin {p q a b z : Nat} (oa : ord p q a) (ob : ord p q b)
    (h : z ∈ bopP a b) : ord p q z := by
  have hop := (Finset.mem_filter.mp h).1
  rw [Finset.mem_insert, Finset.mem_singleton] at hop
  rcases hop with rfl | rfl
  · intro hz
    simp only [Nat.testBit_and, Bool.and_eq_true] at hz ⊢
    exact ⟨oa hz.1, ob hz.2⟩
  · intro hz
    simp only [Nat.testBit_or, Bool.or_eq_true] at hz ⊢
    exact hz.imp oa ob

theorem ord_of_no_not {p q : Nat} (k : Nat) (s : Finset Nat)
    (ho : ∀ v ∈ s, ord p q v)
    (run : live bopP uopP M60 k false s) : ord p q M60 := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at run
    exact ho _ (run ▸ Finset.mem_singleton_self _)
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, heq, tail⟩ | ⟨now, _⟩
    · exact ih _ ho skip
    · apply ih _ ?_ tail
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ord_bin (ho _ ha) (ho _ hb) hz
      · apply ho; rw [heq]; simp [hv]
    · cases now

theorem flip_order {p q r s a : Nat}
    (mp : M2.testBit p = true) (mq : M2.testBit q = true)
    (mr : M2.testBit r = true) (ms : M2.testBit s = true)
    (middle : ord q r a) :
    ord p q (M2 ^^^ a) ∨ ord r s (M2 ^^^ a) := by
  unfold ord at *
  simp only [Nat.testBit_xor, mp, mq, mr, ms, Bool.true_xor]
  cases qa : a.testBit q <;> cases ra : a.testBit r <;> simp_all

theorem chain_impossible (p q r s : Nat)
    (mp : M2.testBit p = true) (mq : M2.testBit q = true)
    (mr : M2.testBit r = true) (ms : M2.testBit s = true)
    (tp : M60.testBit p = true) (tq : M60.testBit q = false)
    (tr : M60.testBit r = true) (ts : M60.testBit s = false)
    (k : Nat) (u : Bool) (bank : Finset Nat)
    (ho : ∀ v ∈ bank, ord p q v ∧ ord q r v ∧ ord r s v)
    (run : live bopP uopP M60 k u bank) : False := by
  induction k generalizing u bank with
  | zero =>
    change bank = {M60} at run; subst bank
    have d := (ho M60 (by simp)).1 tp
    rw [tq] at d; cases d
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, heq, tail⟩
      | ⟨_, a, ha, z, hz, _, rest, heq, tail⟩
    · exact ih _ _ ho skip
    · apply ih _ _ ?_ tail
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · have aa := ho _ ha
        have bb := ho _ hb
        exact ⟨ord_bin aa.1 bb.1 hz, ord_bin aa.2.1 bb.2.1 hz,
          ord_bin aa.2.2 bb.2.2 hz⟩
      · apply ho; rw [heq]; simp [hv]
    · have eq := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      subst z
      have hrest : ∀ v ∈ rest, ord p q v ∧ ord q r v ∧ ord r s v := by
        intro v hv; apply ho; rw [heq]; simp [hv]
      rcases flip_order mp mq mr ms (ho _ ha).2.1 with x | y
      · have bad := ord_of_no_not k _ (fun v hv =>
          (Finset.mem_insert.mp hv).elim (fun e => e ▸ x) (fun h => (hrest v h).1)) tail tp
        rw [tq] at bad; cases bad
      · have bad := ord_of_no_not k _ (fun v hv =>
          (Finset.mem_insert.mp hv).elim (fun e => e ▸ y) (fun h => (hrest v h).2.2)) tail tr
        rw [ts] at bad; cases bad

structure Four where
  p : Nat
  q : Nat
  r : Nat
  s : Nat

def verify (ws : List Nat) (f : Four) : Bool :=
  (M2.testBit f.p && M2.testBit f.q && M2.testBit f.r && M2.testBit f.s &&
    M60.testBit f.p && !M60.testBit f.q && M60.testBit f.r && !M60.testBit f.s) &&
    ws.all (fun x => (!x.testBit f.p || x.testBit f.q) &&
      (!x.testBit f.q || x.testBit f.r) && (!x.testBit f.r || x.testBit f.s))

theorem verified (ws : List Nat) (f : Four) (h : verify ws f = true)
    {k u} (livews : live bopP uopP M60 k u ws.toFinset) : False := by
  unfold verify at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨mp,mq⟩,mr⟩,ms⟩,tp⟩,tq⟩,tr⟩,ts⟩,ho⟩ := h
  apply chain_impossible f.p f.q f.r f.s mp mq mr ms tp tq tr ts k u ws.toFinset ?_ livews
  intro v hv
  obtain ⟨⟨a,b⟩,c⟩ := ho _ (List.mem_toFinset.mp hv)
  have imp (i j) (h : ((!v.testBit i) || v.testBit j) = true) : ord i j v := by
    intro yes
    simpa [yes] using h
  exact ⟨imp _ _ a, imp _ _ b, imp _ _ c⟩

def guess (a b : Nat) (ws : List Nat) : Option Four := Id.run do
  let lost := Nat.xor M60 (ncuts false ws)
  if lost == 0 then return none
  let colMask := 2 ^ b - 1
  let back := Nat.xor M60 (ws.foldl (fun v w => v ||| (nsepA w)) 0)
  let indices := List.range a
  let cols := indices.foldl (fun v i => v ||| ((lost >>> (i*b)) &&& colMask)) 0
  for i in indices do
    let low := (lost >>> (i*b)) &&& colMask
    if low != 0 then
      let cross := (back >>> (i*b)) &&& cols
      if cross != 0 then
        let j := cross.log2
        let l := low.log2
        for h in indices do
          if lost.testBit (h*b+j) then
            return some ⟨h*b+j, P+(h*b+j), i*b+l, P+(i*b+l)⟩
  return none

def kill (a b : Nat) (ws : List Nat) : Bool :=
  match guess a b ws with
  | none => false
  | some f => verify ws f

theorem noKill {a b ws k u} (h : live bopP uopP M60 k u ws.toFinset) : kill a b ws = false := by
  unfold kill
  split
  · rfl
  · rename_i f hf
    cases hv : verify ws f
    · rfl
    · exact False.elim (verified _ f hv h)

def reduced (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      (ws == [M60]) || (kidsL u (k+1) ws).any (fun c => reduced a b (k+1) c.1 c.2)

theorem reducedComplete (a b : Nat) (k : Nat) : ∀ u (ws : List Nat), ws.Nodup →
    live bopP uopP M60 k u ws.toFinset → reduced a b k u ws = true := by
  induction k with
  | zero => intro u ws hn h; exact nopt_complete 0 u ws hn h
  | succ k ih =>
    cases k with
    | zero =>
      intro u ws hn h; exact nopt_complete 1 u ws hn h
    | succ k =>
      intro u ws hn h
      rw [reduced]
      split
      · exact nopt_complete _ _ _ hn h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
        by_cases hg : ws = [M60]
        · left; simp [hg]
        · right
          obtain ⟨c,hc,hnd,ht⟩ := step_kidsL hn h hg
          exact ⟨c, hc, ih c.1 c.2 hnd ht⟩

def goodBank (a b fuel : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt fuel)).all (fun l => !reduced a b fuel true l)

lemma noBuildFast (a b : Nat) {k : Nat} {xs : List Nat} (hnd : xs.Nodup) (hc : goodBank a b k xs = true)
    (hb : build bopP uopP M60 k true xs.toFinset) : False := by
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := xs.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k true l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : rootAt k l = true := by
    unfold rootAt
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hlen : Nat.beq l.length (k + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hlive'
      · simp only [Bool.not_true]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h
      · rfl
  have hl_root : l ∈ xs.sublists.filter (rootAt k) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have no := List.all_eq_true.mp hc l hl_root
  rw [reducedComplete a b k true l hl_nd hlive'] at no
  contradiction

lemma localExcludesFast (a b : Nat) {k t m T n cap budget : Nat} {S : Finset Nat} {rows xs : List Nat}
    (hk : k ≤ budget) (ht1 : t ≤ 1) (hn : n &&& m = n) (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (save : budget ≤ cap + (S.filter (Cst n)).card) (length : rows.length = 648)
    (hm : pack rows n = M2) (ht : pack rows (T &&& n) = M60) (nd : xs.Nodup)
    (inputs : ∀ a ∈ S, Available xs.toFinset (pack rows (a &&& n)))
    (checked : goodBank a b cap xs = true) (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,hu,hs⟩ := h.const hn h0 h1
  apply noBuildFast a b nd checked
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild length hm ht hs (by omega) xs.toFinset
  rintro x (⟨a,ha,rfl⟩ | hx)
  · exact inputs a ha
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero rows)
    · have eq : x = n := hx
      exact Or.inr (Or.inl (eq ▸ hm))

end ChainWide

namespace WideGlue

open OneNotParam.Table124760
open OneNotParam.Projection124760
open ChainWide

abbrev Node := Bool × List Nat

def denied (a b k : Nat) (work : List Node) :=
  work.all fun p => !reduced a b k p.1 p.2

def children (a b k : Nat) (work : List Node) : List Node :=
  (work.flatMap fun p => if kill a b p.2 then [] else kidsL p.1 k p.2).eraseDups

def noGoal (work : List Node) := work.all fun p => !(p.2 == [M60])

end WideGlue

namespace ChunkGlue

open WideGlue ChainWide

end ChunkGlue

namespace RootGlue

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open OneNotParam.Projection124760 OneNotParam.Table124760

def full36 : Nat := 68719476735
def target36 : Nat := 14514288807
def roots36 : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def row36 (i : Fin 36) : Fin 6 := ⟨i.val / 6, by omega⟩
def col36 (i : Fin 36) : Fin 6 := ⟨i.val % 6, by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma circuitSol (D : Circuit) (fan : FanInTwo D)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) :
    Sol Z0 full36 target36 D.size (PEqualNP.NotBracket.notCount D) (C full36 (roots36.toFinset : Set Nat)) := by
  obtain ⟨gs,o⟩ := D
  have bounded : ∀ x ∈ roots36, x &&& full36 = x := by decide +kernel
  have init : ∀ i : Fin 36, roots36.map (fun x => x.testBit i.val) = oneEach (row36 i) (col36 i) := by decide +kernel
  have idx : ∀ i : Fin 36, 6*(row36 i).val+(col36 i).val = i.val := by decide +kernel
  have hsub := getD_mem (S := {x | x &&& full36 = x}) (ex_sub full36 (gs := gs) bounded) (by simp) o
  have hout : (ex full36 gs roots36).getD o 0 = target36 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases h : k < 36
    · have mask : full36.testBit k = true := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
      rw [← getD_map, ex_bit full36 mask gs roots36 fan, init ⟨k,h⟩]
      have he := rep (row36 ⟨k,h⟩) (col36 ⟨k,h⟩)
      dsimp only at he
      rw [idx ⟨k,h⟩] at he
      exact he
    · have m : full36.testBit k = false := by
        have eq : full36 = 2^36-1 := by decide
        rw [eq, Nat.testBit_two_pow_sub_one]; simp [h]
      have ht : target36 &&& full36 = target36 := by decide
      have hb := congrArg (fun x : Nat => x.testBit k) hsub
      have hbt := congrArg (fun x : Nat => x.testBit k) ht
      simp only [Nat.testBit_and,m,Bool.and_false] at hb hbt
      exact hb.symm.trans hbt
  have hnc : notCountList gs = PEqualNP.NotBracket.notCount ⟨gs, o⟩ := rfl
  rw [← hnc]
  exact ex_sol full36 gs roots36 _ (fun x hx => Or.inl (List.mem_toFinset.mpr hx))
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fan ⟨o,hout⟩

def rowStock : List Nat := [63,4032,258048,16515072,1056964608,67645734912]
def colStock : List Nat := [1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def rowPairs : List (Nat × Nat) := [(0,6),(5,23),(1,25),(1,31),(6,12),(6,18),(6,24),(6,30),(17,23),(13,25),(13,31),(19,25),(19,31),(26,32)]
def colPairs : List (Nat × Nat) := [(6,7),(24,26),(0,3),(0,4),(6,11),(7,8),(1,3),(1,4),(19,23),(2,3),(2,4),(8,11),(33,34),(3,5),(4,5)]
def rowSets : List (List Nat) := [[63,4032,258048,16515072,1056964608],[63,4032,258048,16515072,67645734912],[63,4032,258048,1056964608,67645734912],[4032,16515072,1056964608,67645734912],[63,4032,16515072,1056964608,67645734912],[63,258048,16515072,1056964608,67645734912],[4032,258048,16515072,1056964608,67645734912],[63,4032,258048,16515072,1056964608,67645734912]]
def colSets : List (List Nat) := [[1090785345,2181570690,4363141380,8726282760,17452565520],[1090785345,2181570690,4363141380,8726282760,34905131040],[1090785345,2181570690,4363141380,17452565520,34905131040],[1090785345,2181570690,8726282760,17452565520,34905131040],[1090785345,4363141380,8726282760,17452565520,34905131040],[2181570690,4363141380,8726282760,17452565520,34905131040],[1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]]
def supports : List Nat := [2015,2031,2039,2042,2043,2045,2046,2047,3039,3055,3063,3066,3067,3069,3070,3071,3551,3567,3575,3578,3579,3581,3582,3583,3807,3823,3831,3834,3835,3837,3838,3839,3935,3951,3959,3962,3963,3965,3966,3967,3999,4015,4023,4026,4027,4029,4030,4031,4063,4079,4087,4090,4091,4093,4094,4095]

def stock (m : Nat) : List Nat :=
  (roots36.zipIdx.filter (fun p => m.testBit p.2)).map Prod.fst

def obligation (m : Nat) : Prop :=
  ∀ k ≤ 13, ∀ t ≤ 1, ¬ Min Z0 full36 target36 k t (stock m).toFinset

def passes (ps : List (Nat × Nat)) (l : List Nat) : Bool :=
  ps.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowTest :
    (rowStock.sublists.filter (passes rowPairs)).all (fun l => rowSets.contains l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem colTest :
    (colStock.sublists.filter (passes colPairs)).all (fun l => colSets.contains l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem combineSets :
    ∀ r ∈ rowSets, ∀ c ∈ colSets, ∃ m ∈ supports, r ++ c = stock m := by decide +kernel

theorem splitPass {l r c : List Nat} (he : l = r ++ c)
    (hr : r.Sublist rowStock) (hc : c.Sublist colStock) (h : passes (rowPairs ++ colPairs) l = true) :
    passes rowPairs r = true ∧ passes colPairs c = true := by
  have hrow : ∀ p ∈ rowPairs, ∀ w ∈ colStock, w.testBit p.1 = w.testBit p.2 := by decide +kernel
  have hcol : ∀ p ∈ colPairs, ∀ w ∈ rowStock, w.testBit p.1 = w.testBit p.2 := by decide +kernel
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    have h1 := List.all_eq_true.mp h p (List.mem_append_left _ hp)
    obtain ⟨w, hw, sep⟩ := List.any_eq_true.mp h1
    rw [he, List.mem_append] at hw
    refine List.any_eq_true.mpr ⟨w, hw.resolve_right ?_, sep⟩
    intro hmem
    simp [hrow p hp w (hc.subset hmem)] at sep
  · apply List.all_eq_true.mpr
    intro p hp
    have h1 := List.all_eq_true.mp h p (List.mem_append_right _ hp)
    obtain ⟨w, hw, sep⟩ := List.any_eq_true.mp h1
    rw [he, List.mem_append] at hw
    refine List.any_eq_true.mpr ⟨w, hw.resolve_left ?_, sep⟩
    intro hmem
    simp [hcol p hp w (hr.subset hmem)] at sep

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes (closed : ∀ m ∈ supports, obligation m)
    (q u : Nat) (hq : q ≤ 13) (hu : u ≤ 1)
    (hs : Sol Z0 full36 target36 q u (C full36 (roots36.toFinset : Set Nat))) : False := by
  apply rootCases full36 target36 roots36 (rowPairs ++ colPairs) hq hu
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hs
  intro l hl k hk t ht hm
  have hsub := List.mem_sublists.mp (List.mem_filter.mp hl).1
  change l.Sublist (rowStock ++ colStock) at hsub
  obtain ⟨r,c,he,hr,hc⟩ := List.sublist_append_iff.mp hsub
  obtain ⟨pr,pc⟩ := splitPass he hr hc (List.mem_filter.mp hl).2
  have hrow := List.contains_iff_mem.mp (List.all_eq_true.mp rowTest r
    (List.mem_filter.mpr ⟨List.mem_sublists.mpr hr,pr⟩))
  have hcol := List.contains_iff_mem.mp (List.all_eq_true.mp colTest c
    (List.mem_filter.mpr ⟨List.mem_sublists.mpr hc,pc⟩))
  obtain ⟨m,member,stockEq⟩ := combineSets r hrow c hcol
  exact closed m member k hk t ht (he.trans stockEq ▸ hm)

theorem lower (closed : ∀ m ∈ supports, obligation m) (D : Circuit) (fan : FanInTwo D)
    (hn : PEqualNP.NotBracket.notCount D ≤ 1)
    (rep : Represents (fun i j : Fin 6 => target36.testBit (6*i.val+j.val)) D) : 14 ≤ D.size := by
  by_contra! h
  exact excludes closed D.size (PEqualNP.NotBracket.notCount D) (by omega) hn (circuitSol D fan rep)

end RootGlue

namespace ChartGlue

open RootGlue
open OneNotParam.Projection124760
open OneNotParam.Table124760
open ChainWide

def Fits (s m k : Nat) (yes no xs : List Nat) : Prop :=
  let rows := rectRows yes no
  m &&& full36 = m ∧ target36 &&& m ≠ 0 ∧ target36 &&& m ≠ m ∧
  13 ≤ k + (((stock s).toFinset).filter (Cst m)).card ∧
  rows.length = 648 ∧ pack rows m = M2 ∧ pack rows (target36 &&& m) = M60 ∧
  xs.Nodup ∧ ∀ a ∈ (stock s).toFinset, Available xs.toFinset (pack rows (a &&& m))

def quickFits (s m k : Nat) (yes no xs : List Nat) : Prop :=
  m &&& full36 = m ∧ target36 &&& m ≠ 0 ∧ target36 &&& m ≠ m ∧
  13 ≤ k + (((stock s).toFinset).filter (Cst m)).card ∧
  648 = 648 ∧ FastRectangle.value yes no m = M2 ∧ FastRectangle.value yes no (target36 &&& m) = M60 ∧
  xs.Nodup ∧ ∀ a ∈ (stock s).toFinset, Available xs.toFinset (FastRectangle.value yes no (a &&& m))

instance (s m k : Nat) (yes no xs : List Nat) : Decidable (Fits s m k yes no xs) := by
  letI : Decidable (quickFits s m k yes no xs) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits s m k yes no xs)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

theorem certifies {s m k : Nat} {yes no xs : List Nat} (h : Fits s m k yes no xs)
    (checked : goodBank yes.length no.length k xs = true) : obligation s := by
  intro q hq t ht live
  obtain ⟨hn,h0,h1,save,length,hm,hg,nd,inputs⟩ := h
  exact localExcludesFast yes.length no.length (n := m) (cap := k) (rows := rectRows yes no) (xs := xs)
    hq ht hn h0 h1 save length hm hg nd inputs checked live

end ChartGlue

namespace TwinRow

open OneNotParam.Projection124760
open RootGlue

theorem repack {m T q u : Nat} {S : Set Nat} (rows : List Nat) (h : Sol Z0 m T q u S) :
    Sol Z0 (pack rows m) (pack rows T) q u ((pack rows) '' S) := by
  induction h with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q u s a ha _ ih =>
    refine .un (a := pack rows a) ⟨a, ha, rfl⟩ ?_
    simpa only [Set.image_insert_eq, pack_xor] using ih
  | @bi q u s d a b ha hb _ _ ih =>
    refine .bi (d := d) (a := pack rows a) (b := pack rows b)
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (al0 _ _ _) ?_
    simpa only [Set.image_insert_eq, pack_op] using ih

theorem eliminate {m n T k t : Nat} {S : Finset Nat} (rows : List Nat)
    (hn : n &&& m = n) (nz : T &&& n ≠ 0) (no : T &&& n ≠ n)
    (paid : 0 < (S.filter (Cst n)).card)
    (mask : pack rows n = m) (target : pack rows (T &&& n) = T)
    (roots : ∀ a ∈ S, pack rows (a &&& n) = 0 ∨ pack rows (a &&& n) = m ∨ pack rows (a &&& n) ∈ S)
    (h : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,hu,hs⟩ := h.const hn nz no
  have projected := repack rows hs
  rw [mask,target] at projected
  apply h.2 q (by omega) u hu
  apply projected.mono le_rfl le_rfl
  rintro x ⟨y,hy,rfl⟩
  rcases hy with ⟨a,ha,rfl⟩ | hy
  · rcases roots a ha with hz | ho | hb
    · simp [C,hz]
    · simp [C,ho]
    · exact sub_C m S hb
  · rcases hy with rfl | hy
    · simp [C,pack_zero]
    · have eq : y = n := hy
      simp [C,eq,mask]

def masks : List Nat := [4094,4030,3966,3838,3582,3070,2046,4091,4027,3963,3835,3579,3067,2043]

def removed (s : Nat) := if s.testBit 0 then 0 else 2

def kept (s : Nat) := if s.testBit 0 then 2 else 0

def remaining (s : Nat) := full36 ^^^ (63 <<< (6 * removed s))

def copies (s : Nat) : List Nat :=
  (List.range 36).map fun j => if j / 6 = removed s then 6 * kept s + j % 6 else j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twinFacts : ∀ s ∈ masks,
    remaining s &&& full36 = remaining s ∧ target36 &&& remaining s ≠ 0 ∧
    target36 &&& remaining s ≠ remaining s ∧ 0 < ((stock s).toFinset.filter (Cst (remaining s))).card ∧
    pack (copies s) (remaining s) = full36 ∧ pack (copies s) (target36 &&& remaining s) = target36 ∧
    ∀ a ∈ (stock s).toFinset, pack (copies s) (a &&& remaining s) = 0 ∨
      pack (copies s) (a &&& remaining s) = full36 ∨ pack (copies s) (a &&& remaining s) ∈ (stock s).toFinset := by
  decide +kernel

theorem closed {s : Nat} (hs : s ∈ masks) : obligation s := by
  intro k _ t _ h
  obtain ⟨hn,nz,no,paid,mask,target,input⟩ := twinFacts s hs
  exact eliminate (copies s) hn nz no paid mask target input h

end TwinRow

namespace FastStream

open ChainWide OneNotParam.Table124760
open OneNotParam.Projection124760

def scan (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1) (scan a b (k+1) true) (scan a b (k+1) false) ws

theorem same (a b k : Nat) (u : Bool) (ws : List Nat) :
    reduced a b k u ws = scan a b k u ws := by
  induction k generalizing u ws with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [reduced, scan]
      split
      · rfl
      · split
        · rfl
        · rw [stepF_eq]
          congr 2
          funext p
          cases p with
          | mk v ys => cases v <;> exact ih _ _

def verify (a b cap : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt cap)).all (fun ws => !scan a b cap true ws)

theorem checked {a b cap : Nat} {xs : List Nat} (h : verify a b cap xs = true) :
    goodBank a b cap xs = true := by
  simpa only [goodBank,verify,same] using h

end FastStream

namespace CreditWords

open OneNotParam.Table124760

def pos (b : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | a+1,x => (pos b a (x >>> 1) <<< b) ||| (if x.testBit 0 then (1 <<< b)-1 else 0)

def packed (a b x : Nat) : Nat :=
  let mask := (1 <<< (a*b))-1
  let fill := M60 ^^^ mask
  let neg := (x >>> a) * (mask/((1 <<< b)-1))
  (pos b a x ||| (if x.testBit 0 then fill else 0)) |||
    ((neg ||| (if x.testBit a then fill else 0)) <<< 324)

def pool (a b : Nat) (xs : List Nat) := xs.map (packed a b)

end CreditWords

namespace Local2043
open CreditWords ChainWide
def bank := pool 7 5 [832,1548,2160,3074,168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local2043

namespace Local2047
open CreditWords ChainWide
def bank := pool 5 7 [656,774,2116,3096,42,225]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
end Local2047

namespace Local3551
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 2031616 676500,pword 1984 811800,pword 2095104 1082400,pword 65472 2029501]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 7 bank = true := by decide +kernel

end Local3551

namespace Local3575
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 516096 49932,pword 8064 99864,pword 524161 332880,pword 516096 399456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 3 6 7 bank = true := by decide +kernel

end Local3575

namespace Local3581
open CreditWords ChainWide
def bank := pool 6 6 [148,546,780,2057,3120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
end Local3581

namespace Local3823
open CreditWords ChainWide
def bank := pool 6 6 [546,780,1029,2184,3120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
end Local3823

namespace Local3831
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 135291469824 21815706900,pword 33546240 26178848280,pword 524160 34905131040,pword 137405399040 104715393120,pword 33030144 65447120701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := by decide +kernel

end Local3831

namespace Local3837
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 131041 279620,pword 7680 838860,pword 2088960 1118480,pword 480 1677720]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 7 bank = true := by decide +kernel

end Local3837

namespace Local3965
open OneNotParam.Table124760 OneNotParam.Projection124760 ChainWide

def bank : List Nat := [pword 8064 149796,pword 458864 149796,pword 516096 299592,pword 64512 449389]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 3 7 bank = true := by decide +kernel

end Local3965

namespace Local4079
open CreditWords ChainWide
def bank := pool 5 7 [400,774,1092,2561,3096,42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
end Local4079

namespace Local4087
open CreditWords ChainWide
def bank := pool 7 5 [322,792,1041,2564,3168,168]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local4087

namespace Local4093
open CreditWords ChainWide
def bank := pool 7 5 [530,1344,1548,2160,168,387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 8 bank = true := FastStream.checked (by decide +kernel)
end Local4093

namespace Families
open ChartGlue RootGlue ChainWide

theorem closed2015 : obligation 2015 :=
  certifies (m := 45812809728) (k := 7) (yes := [33,29,19]) (no := [35,31,25,27,23,21])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed2031 : obligation 2031 :=
  certifies (m := 596379840) (k := 7) (yes := [29,24,11,7,19,18]) (no := [25,6,23])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed2039 : obligation 2039 :=
  certifies (m := 45812809728) (k := 7) (yes := [19,29,33]) (no := [23,21,27,25,35,31])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed2045 : obligation 2045 :=
  certifies (m := 596379840) (k := 7) (yes := [11,7,29,24,18,19]) (no := [6,25,23])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed2047 : obligation 2047 :=
  certifies (m := 50175934464) (k := 8) (yes := [29,20,19,32,33]) (no := [26,25,27,23,21,35,31])
    (xs := Local2047.bank) (by decide +kernel) Local2047.checked
theorem closed3055 : obligation 3055 :=
  certifies (m := 869010624) (k := 8) (yes := [29,24,7,11,19,18]) (no := [28,25,10,6,22,23])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3063 : obligation 3063 :=
  certifies (m := 869010624) (k := 8) (yes := [19,18,11,7,29,24]) (no := [22,23,10,6,28,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3069 : obligation 3069 :=
  certifies (m := 869010624) (k := 8) (yes := [7,11,18,19,24,29]) (no := [10,6,22,23,28,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3551 : obligation 3551 :=
  certifies (m := 45108166698) (k := 7) (yes := [33,19,1,5]) (no := [31,35,21,23,3])
    (xs := Local3551.bank) (by decide +kernel) Local3551.checked
theorem closed3567 : obligation 3567 :=
  certifies (m := 45812809728) (k := 7) (yes := [29,33,19]) (no := [27,25,31,35,21,23])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3575 : obligation 3575 :=
  certifies (m := 45812809728) (k := 7) (yes := [19,33,29]) (no := [21,23,35,31,27,25])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3581 : obligation 3581 :=
  certifies (m := 732695232) (k := 8) (yes := [7,11,18,19,24,29]) (no := [9,6,21,23,27,25])
    (xs := Local3581.bank) (by decide +kernel) Local3581.checked
theorem closed3583 : obligation 3583 :=
  certifies (m := 45812809770) (k := 8) (yes := [33,1,19,5,29]) (no := [3,21,27,25,31,23,35])
    (xs := Local4079.bank) (by decide +kernel) Local4079.checked
theorem closed3807 : obligation 3807 :=
  certifies (m := 41439725952) (k := 7) (yes := [32,29,11,7]) (no := [35,31,26,25,8])
    (xs := Local3551.bank) (by decide +kernel) Local3551.checked
theorem closed3823 : obligation 3823 :=
  certifies (m := 42530245056) (k := 8) (yes := [29,24,11,7,32,30]) (no := [26,25,8,6,35,31])
    (xs := Local3823.bank) (by decide +kernel) Local3823.checked
theorem closed3831 : obligation 3831 :=
  certifies (m := 49404185472) (k := 8) (yes := [20,19,7,11,32,33]) (no := [23,21,8,9,31,35])
    (xs := Local3831.bank) (by decide +kernel) Local3831.checked
theorem closed3837 : obligation 3837 :=
  certifies (m := 40812153216) (k := 7) (yes := [7,11,32,20,19]) (no := [8,31,35,23])
    (xs := Local3837.bank) (by decide +kernel) Local3837.checked
theorem closed3935 : obligation 3935 :=
  certifies (m := 45812809728) (k := 7) (yes := [33,19,29]) (no := [31,35,23,21,25,27])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3951 : obligation 3951 :=
  certifies (m := 45812809728) (k := 7) (yes := [29,19,33]) (no := [25,27,21,23,31,35])
    (xs := Local3575.bank) (by decide +kernel) Local3575.checked
theorem closed3959 : obligation 3959 :=
  certifies (m := 596379840) (k := 7) (yes := [19,18,7,11,29,24]) (no := [23,6,25])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed3965 : obligation 3965 :=
  certifies (m := 596379840) (k := 7) (yes := [7,11,19,18,24,29]) (no := [6,23,25])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed3999 : obligation 3999 :=
  certifies (m := 46182170667) (k := 8) (yes := [30,33,18,19,0,1,5]) (no := [31,35,23,21,3])
    (xs := Local2043.bank) (by decide +kernel) Local2043.checked
theorem closed4015 : obligation 4015 :=
  certifies (m := 596379840) (k := 7) (yes := [24,29,18,19,7,11]) (no := [25,23,6])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed4023 : obligation 4023 :=
  certifies (m := 596379840) (k := 7) (yes := [18,19,24,29,11,7]) (no := [23,25,6])
    (xs := Local3965.bank) (by decide +kernel) Local3965.checked
theorem closed4029 : obligation 4029 :=
  certifies (m := 37590141120) (k := 7) (yes := [7,11,30,18,19]) (no := [6,31,35,23])
    (xs := Local3837.bank) (by decide +kernel) Local3837.checked
theorem closed4031 : obligation 4031 :=
  certifies (m := 38177343680) (k := 8) (yes := [18,24,30,7,19,11,29]) (no := [6,25,31,23,35])
    (xs := Local4087.bank) (by decide +kernel) Local4087.checked
theorem closed4063 : obligation 4063 :=
  certifies (m := 45812809770) (k := 8) (yes := [33,1,19,5,29]) (no := [3,21,27,31,25,35,23])
    (xs := Local2047.bank) (by decide +kernel) Local2047.checked
theorem closed4079 : obligation 4079 :=
  certifies (m := 50175934464) (k := 8) (yes := [29,20,19,32,33]) (no := [26,25,27,21,23,31,35])
    (xs := Local4079.bank) (by decide +kernel) Local4079.checked
theorem closed4087 : obligation 4087 :=
  certifies (m := 664537536) (k := 8) (yes := [19,18,20,11,7,29,24]) (no := [23,6,8,25,26])
    (xs := Local4087.bank) (by decide +kernel) Local4087.checked
theorem closed4093 : obligation 4093 :=
  certifies (m := 38177343680) (k := 8) (yes := [7,19,11,29,18,24,30]) (no := [25,31,23,35,6])
    (xs := Local4093.bank) (by decide +kernel) Local4093.checked
end Families

namespace Ledger
open RootGlue

def ready : List Nat := [2015,2031,2039,2043,2045,2046,2047,3055,3063,3067,3069,3070,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3935,3951,3959,3963,3965,3966,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094]
def pending : List Nat := [2042,3039,3066,3071,3578,3834,3839,3962,3967,4026,4090,4095]

theorem discharge {s : Nat} (found : s ∈ ready) : obligation s := by
  simp only [ready, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Families.closed2015
  · exact Families.closed2031
  · exact Families.closed2039
  · exact TwinRow.closed (by decide)
  · exact Families.closed2045
  · exact TwinRow.closed (by decide)
  · exact Families.closed2047
  · exact Families.closed3055
  · exact Families.closed3063
  · exact TwinRow.closed (by decide)
  · exact Families.closed3069
  · exact TwinRow.closed (by decide)
  · exact Families.closed3551
  · exact Families.closed3567
  · exact Families.closed3575
  · exact TwinRow.closed (by decide)
  · exact Families.closed3581
  · exact TwinRow.closed (by decide)
  · exact Families.closed3583
  · exact Families.closed3807
  · exact Families.closed3823
  · exact Families.closed3831
  · exact TwinRow.closed (by decide)
  · exact Families.closed3837
  · exact TwinRow.closed (by decide)
  · exact Families.closed3935
  · exact Families.closed3951
  · exact Families.closed3959
  · exact TwinRow.closed (by decide)
  · exact Families.closed3965
  · exact TwinRow.closed (by decide)
  · exact Families.closed3999
  · exact Families.closed4015
  · exact Families.closed4023
  · exact TwinRow.closed (by decide)
  · exact Families.closed4029
  · exact TwinRow.closed (by decide)
  · exact Families.closed4031
  · exact Families.closed4063
  · exact Families.closed4079
  · exact Families.closed4087
  · exact TwinRow.closed (by decide)
  · exact Families.closed4093
  · exact TwinRow.closed (by decide)

theorem finish (other : ∀ m ∈ pending, obligation m) : ∀ m ∈ supports, obligation m := by
  intro m hm
  have all : ∀ i ∈ supports, i ∈ ready ∨ i ∈ pending := by decide +kernel
  exact (all m hm).elim discharge (other m)

end Ledger

end PEqualNP.Outside.V_meta_124919__k14_aux

namespace PEqualNP.Outside.V_meta_124919__k14_aux

namespace ZeroLift

open OneNotParam.Projection124760

theorem cutSol {m n T q u : Nat} {s : Set Nat} (hn : n &&& m = n)
    (run : Sol Z0 m T q u s) :
    Sol Z0 n (T &&& n) q u ((fun x => x &&& n) '' s) := by
  induction run with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q u s a ha _ ih =>
    refine .un (a := a &&& n) ?_ ?_
    · exact ⟨a, ha, rfl⟩
    · simpa only [Set.image_insert_eq, and_neg hn] using ih
  | @bi q u s d a b ha hb _ _ ih =>
    refine .bi (d := d) (a := a &&& n) (b := b &&& n) ?_ ?_ (al0 _ _ _) ?_
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · simpa only [Set.image_insert_eq, and_op] using ih

theorem cutAvailable {m n : Nat} {S : Finset Nat} (f : Nat → Nat)
    (hn : n &&& m = n) (low : ∀ x ∈ S, f x &&& n = x) :
    (fun x => x &&& n) '' C m (S.image f) ⊆ C n S := by
  rintro x ⟨y, (hy | hy), rfl⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    change f z &&& n ∈ C n (S : Set Nat)
    rw [low z hz]
    exact sub_C n _ hz
  · rcases hy with rfl | hy
    · simp [C]
    · have h : y = m := hy
      change y &&& n ∈ C n (S : Set Nat)
      rw [h, Nat.and_comm, hn]
      simp [C]

theorem liftLive {n m T k t : Nat} {S : Finset Nat} (hn : n &&& m = n)
    (h : Min Z0 n T k t S) (f : Nat → Nat)
    (low : ∀ x ∈ S, f x &&& n = x) (bound : ∀ x ∈ S, f x &&& m = f x) :
    ∃ z, z &&& n = T ∧ z &&& m = z ∧ Live Z0 m z k t (S.image f) := by
  obtain ⟨live, minimal⟩ := h
  induction live generalizing f with
  | stop =>
    refine ⟨f T, low _ (by simp), bound _ (by simp), ?_⟩
    simpa using (Live.stop : Live Z0 m (f T) 0 0 {f T})
  | @un k t a U live ih =>
    have step : Un n a (insert a U) (insert (a ^^^ n) U) := ⟨U, rfl, rfl⟩
    have fresh : a ^^^ n ∉ U := fun hm => step.fresh live minimal (sub_C _ _ (by simp [hm]))
    let g (x : Nat) := if x = a ^^^ n then f a ^^^ m else f x
    have eqU : U.image g = U.image f := by
      apply Finset.image_congr
      intro x hx
      have ne : x ≠ a ^^^ n := fun e => fresh (e ▸ hx)
      simp [g, ne]
    have ha := low a (by simp)
    have hb := bound a (by simp)
    have gn : ∀ x ∈ insert (a ^^^ n) U, g x &&& n = x := by
      intro x hx
      by_cases e : x = a ^^^ n
      · subst x; simp [g, and_neg hn, ha]
      · simpa [g, e] using low x (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne hx e))
    have gm : ∀ x ∈ insert (a ^^^ n) U, g x &&& m = g x := by
      intro x hx
      by_cases e : x = a ^^^ n
      · subst x; simp [g, and_neg (Nat.and_self m), hb]
      · simpa [g, e] using bound x (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne hx e))
    obtain ⟨z, lz, bz, run⟩ := ih g gn gm (step.min live minimal).2
    rw [Finset.image_insert, eqU] at run
    simp only [g, ite_eq_left rfl] at run
    refine ⟨z, lz, bz, ?_⟩
    rw [Finset.image_insert]
    exact .un run
  | @bi k t d a b U ab allow live ih =>
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨ab, U, rfl, rfl, allow⟩
    have fresh : op d a b ∉ U := fun hm => step.fresh live minimal (sub_C _ _ (by simp [hm]))
    let g (x : Nat) := if x = op d a b then op d (f a) (f b) else f x
    have eqU : U.image g = U.image f := by
      apply Finset.image_congr
      intro x hx
      have ne : x ≠ op d a b := fun e => fresh (e ▸ hx)
      simp [g, ne]
    have la := low a (by simp)
    have lb := low b (by simp)
    have ba := bound a (by simp)
    have bb := bound b (by simp)
    have gn : ∀ x ∈ insert (op d a b) U, g x &&& n = x := by
      intro x hx
      by_cases e : x = op d a b
      · subst x; simp [g, and_op, la, lb]
      · simpa [g, e] using low x (by simp [Finset.mem_of_mem_insert_of_ne hx e])
    have gm : ∀ x ∈ insert (op d a b) U, g x &&& m = g x := by
      intro x hx
      by_cases e : x = op d a b
      · subst x; simp [g, and_op, ba, bb]
      · simpa [g, e] using bound x (by simp [Finset.mem_of_mem_insert_of_ne hx e])
    obtain ⟨z, lz, bz, run⟩ := ih g gn gm (step.min live minimal).2
    rw [Finset.image_insert, eqU] at run
    simp only [g, ite_eq_left rfl] at run
    have distinct : f a ≠ f b := fun e => ab (la.symm.trans ((congrArg (fun x => x &&& n) e).trans lb))
    refine ⟨z, lz, bz, ?_⟩
    rw [Finset.image_insert, Finset.image_insert]
    exact .bi distinct (al0 _ _ _) run

theorem liftMin {n m T k t : Nat} {S : Finset Nat} (hn : n &&& m = n)
    (h : Min Z0 n T k t S) (f : Nat → Nat)
    (low : ∀ x ∈ S, f x &&& n = x) (bound : ∀ x ∈ S, f x &&& m = f x) :
    ∃ z, z &&& n = T ∧ z &&& m = z ∧ Min Z0 m z k t (S.image f) := by
  obtain ⟨z, lz, bz, run⟩ := liftLive hn h f low bound
  refine ⟨z, lz, bz, run, ?_⟩
  intro q hq u hu sol
  have proj := cutSol hn sol
  rw [lz] at proj
  exact h.2 q hq u hu (proj.mono le_rfl le_rfl (cutAvailable f hn low))

end ZeroLift

namespace CounterCore

open OneNotParam.Projection124760
open OneNotParam.Table124760
open ChainWide RootGlue

def half (n : Nat) : Nat := if n % 2 = 0 then n/2 else M60 ^^^ (n/2)

def word (lo hi : Nat) : Nat := half lo ||| ((half hi) <<< 324)

structure Machine where
  positives : Nat
  negatives : Nat
  cap : Nat
  bank : List Nat
  certified : goodBank positives negatives cap bank = true

structure Chart where
  area : Nat
  yes : List Nat
  no : List Nat
  machine : Machine

def Fits (M T : Nat) (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  let rows := rectRows c.yes c.no
  n &&& M = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧
  13 ≤ c.machine.cap + (S.filter (Cst n)).card ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (T &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ a ∈ S, Available c.machine.bank.toFinset (pack rows (a &&& n))

def quickFits (M T : Nat) (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  n &&& M = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧
  13 ≤ c.machine.cap + (S.filter (Cst n)).card ∧
  648 = 648 ∧ FastRectangle.value c.yes c.no n = M2 ∧ FastRectangle.value c.yes c.no (T &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ a ∈ S, Available c.machine.bank.toFinset (FastRectangle.value c.yes c.no (a &&& n))

instance (M T : Nat) (S : Finset Nat) (c : Chart) : Decidable (Fits M T S c) := by
  letI : Decidable (quickFits M T S c) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits M T S c)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

theorem chartRulesOut {M T k t : Nat} {S : Finset Nat} {c : Chart} (fit : Fits M T S c)
    (hk : k ≤ 13) (ht : t ≤ 1) (h : Min Z0 M T k t S) : False := by
  obtain ⟨hn,h0,h1,save,len,hm,hg,nd,input⟩ := fit
  exact localExcludesFast c.machine.positives c.machine.negatives (n := c.area) (cap := c.machine.cap)
    (rows := rectRows c.yes c.no) (xs := c.machine.bank) hk ht hn h0 h1 save len hm hg nd
    input c.machine.certified h

def Case (M T : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ 13, ∀ t ≤ 1, ¬ Min Z0 M T k t S

theorem extendCases (s count M : Nat) (S : Finset Nat) (f : Nat → Nat)
    (fits : full36 &&& M = full36)
    (project : ∀ x ∈ (stock s).toFinset, f x &&& full36 = x)
    (inside : ∀ x ∈ (stock s).toFinset, f x &&& M = f x)
    (image : (stock s).toFinset.image f = S) (limit : M < 68719476736 * count)
    (closed : ∀ b : Fin count, Case M (target36 + 68719476736*b.val) S) : obligation s := by
  intro k hk t ht h
  obtain ⟨z,hz,hb,run⟩ := ZeroLift.liftMin fits h f project inside
  rw [image] at run
  have modEq : z % 2^36 = target36 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact hz
  change z % 68719476736 = target36 at modEq
  have small : z < count * 68719476736 := by
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (hb.symm.trans_le Nat.and_le_right) limit
  have hbnd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 68719476736)).2 small
  have eq := Nat.mod_add_div z 68719476736
  rw [modEq] at eq
  exact closed ⟨z/68719476736,hbnd⟩ k hk t ht (eq.symm ▸ run)

end CounterCore

namespace PaidOracle

open OneNotParam.Projection124760
open OneNotParam.Table124760 ChainWide

def Strong (n T lower quota : Nat) (S : Finset Nat) : Prop :=
  ∀ q < lower, ∀ u ≤ quota, ¬ Sol Z0 n (T &&& n) q u (C n (Im n S))

def FreeOn (n z : Nat) (S : Finset Nat) : Prop :=
  z &&& n = 0 ∨ z &&& n = n ∨ ∃ w ∈ S, w &&& n = z &&& n

instance (n z : Nat) (S : Finset Nat) : Decidable (FreeOn n z S) := by
  unfold FreeOn
  infer_instance

theorem inStock {n z : Nat} {S : Finset Nat} (hz : FreeOn n z S) : z &&& n ∈ C n (Im n S) := by
  rcases hz with e | e | ⟨a,ha,e⟩
  · simp [C,e]
  · simp [C,e]
  · rw [← e]
    exact Im_mem ha

def price (n z bound : Nat) (S : Finset Nat) := if FreeOn n z S then bound else bound-1

theorem descendBinary {n m T bound quota a b : Nat} {S S' : Finset Nat} {d : Bool}
    (prior : Strong n T bound quota S) (step : Bi Z0 d a b S S') :
    Strong n T (price n (op d a b) bound S) quota S' := by
  intro q hq u hu sol
  unfold price at hq
  split at hq
  · rename_i free
    exact prior q hq u hu (sol.mono le_rfl le_rfl (C_Im_sub step.sub.2.2 (inStock free) subset_rfl))
  · exact prior (q+1) (by omega) u hu (step.im sol)

theorem descendUnary {n m T bound a : Nat} {S S' : Finset Nat} (hn : n &&& m = n)
    (prior : Strong n T bound 1 S) (step : Un m a S S') :
    Strong n T (price n (a ^^^ m) bound S) 0 S' := by
  intro q hq u hu sol
  unfold price at hq
  split at hq
  · rename_i free
    exact prior q hq u (by omega) (sol.mono le_rfl le_rfl (C_Im_sub step.sub.2 (inStock free) subset_rfl))
  · exact prior (q+1) (by omega) (u+1) (by omega) (step.im hn sol)

theorem rejects {n m T bound k quota t : Nat} {S : Finset Nat}
    (hn : n &&& m = n) (h0 : T &&& n ≠ 0) (h1 : T &&& n ≠ n)
    (cost : k < bound + (S.filter (Cst n)).card) (hu : t ≤ quota)
    (prior : Strong n T bound quota S) (live : Min Z0 m T k t S) : False := by
  obtain ⟨q,u,hq,ht,sol⟩ := live.const hn h0 h1
  exact prior q (by omega) u (ht.trans hu) sol

theorem start {n T bound : Nat} {S : Finset Nat} (rows xs : List Nat) (a b : Nat)
    (len : rows.length = 648) (mask : pack rows n = M2) (target : pack rows (T &&& n) = M60)
    (nd : xs.Nodup) (stocks : ∀ z ∈ S, Available xs.toFinset (pack rows (z &&& n)))
    (hc : goodBank a b bound xs = true) : Strong n T (bound+1) 1 S := by
  intro q hq u hu run
  apply noBuildFast a b nd hc
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask target run hu xs.toFinset
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact stocks v hv
  · rcases hz with rfl | hz
    · exact Or.inl (pack_zero rows)
    · have e : z = n := hz
      exact Or.inr (Or.inl (e ▸ mask))

end PaidOracle

namespace RawBounds

open OneNotParam.Projection124760

theorem cardBound {m T k t : Nat} {S : Finset Nat} (h : Min Z0 m T k t S) :
    S.card + t ≤ k+1 := by
  obtain ⟨run,small⟩ := h
  induction run with
  | stop => simp
  | @un k t a U tail ih =>
    have step : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U,rfl,rfl⟩
    have ne : a ^^^ m ∉ U := fun hit => step.fresh tail small (Or.inl (by simp [hit]))
    have bound := ih (step.min tail small).2
    rw [Finset.card_insert_of_notMem ne] at bound
    have base := Finset.card_insert_le a U
    omega
  | @bi k t d a b U hab hal tail ih =>
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
      ⟨hab,U,rfl,rfl,hal⟩
    have ne : op d a b ∉ U := fun hit => step.fresh tail small (Or.inl (by simp [hit]))
    have bound := ih (step.min tail small).2
    rw [Finset.card_insert_of_notMem ne] at bound
    have b1 := Finset.card_insert_le b U
    have b2 := Finset.card_insert_le a (insert b U)
    omega

def inc (p q w : Nat) := w.testBit p = true → w.testBit q = true

theorem opInc {p q x y : Nat} (hx : inc p q x) (hy : inc p q y) (d : Bool) :
    inc p q (op d x y) := by
  unfold inc at *
  cases d <;> simp only [op_bit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, Bool.cond_false, Bool.cond_true] <;> tauto

theorem monoSol {m T k t p q : Nat} {S : Set Nat} (run : Sol Z0 m T k t S)
    (ht : t = 0) (ok : ∀ x ∈ S, inc p q x) : inc p q T := by
  induction run with
  | done h => exact ok _ h
  | un _ _ _ => omega
  | @bi k t s d a b ha hb _ _ ih =>
    apply ih ht
    rintro x (rfl | h)
    · exact opInc (ok a ha) (ok b hb) d
    · exact ok x h

theorem negMid {m p q r s x : Nat} (mp : m.testBit p = true) (mq : m.testBit q = true)
    (mr : m.testBit r = true) (ms : m.testBit s = true) (h : inc q r x) :
    inc p q (x ^^^ m) ∨ inc r s (x ^^^ m) := by
  unfold inc at *
  simp only [Nat.testBit_xor,mp,mq,mr,ms,Bool.xor_true]
  cases hq : x.testBit q <;> cases hr : x.testBit r <;> simp_all

theorem chainSol {m T k t p q r s : Nat} {S : Set Nat}
    (mp : m.testBit p = true) (mq : m.testBit q = true)
    (mr : m.testBit r = true) (ms : m.testBit s = true)
    (tp : T.testBit p = true) (tq : T.testBit q = false)
    (tr : T.testBit r = true) (ts : T.testBit s = false)
    (run : Sol Z0 m T k t S) (ht : t ≤ 1)
    (ok : ∀ x ∈ S, inc p q x ∧ inc q r x ∧ inc r s x) : False := by
  induction run with
  | done h =>
    have bad := (ok _ h).1 tp
    rw [tq] at bad
    cases bad
  | @un k t W a ha tail _ =>
    rcases negMid mp mq mr ms (ok a ha).2.1 with front | back
    · have bad := monoSol tail (by omega) (fun x hx => hx.elim
        (fun e => e ▸ front) (fun h => (ok x h).1)) tp
      rw [tq] at bad
      cases bad
    · have bad := monoSol tail (by omega) (fun x hx => hx.elim
        (fun e => e ▸ back) (fun h => (ok x h).2.2)) tr
      rw [ts] at bad
      cases bad
  | @bi k t W d a b ha hb _ _ ih =>
    apply ih ht
    rintro x (rfl | h)
    · exact ⟨opInc (ok a ha).1 (ok b hb).1 d,opInc (ok a ha).2.1 (ok b hb).2.1 d,
        opInc (ok a ha).2.2 (ok b hb).2.2 d⟩
    · exact ok x h

end RawBounds

namespace PaidStep

open OneNotParam.Projection124760 PaidOracle

abbrev Credit := Nat × Nat
abbrev Move := Bool × Nat × Finset Nat

def valid (m T u : Nat) (S : Finset Nat) (L : List Credit) : Prop :=
  ∀ e ∈ L, e.1 &&& m = e.1 ∧ T &&& e.1 ≠ 0 ∧ T &&& e.1 ≠ e.1 ∧ Strong e.1 T e.2 u S

def advance (S : Finset Nat) (z : Nat) (L : List Credit) : List Credit :=
  L.map fun e => (e.1, price e.1 z e.2 S)

theorem validBi {m T u a b : Nat} {S S' : Finset Nat} {d : Bool} {L : List Credit}
    (hv : valid m T u S L) (step : Bi Z0 d a b S S') :
    valid m T u S' (advance S (op d a b) L) := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,hb⟩ := hv w hw
  exact ⟨hn,h0,h1,descendBinary (m := m) hb step⟩

theorem validUn {m T a : Nat} {S S' : Finset Nat} {L : List Credit}
    (hv : valid m T 1 S L) (step : Un m a S S') :
    valid m T 0 S' (advance S (a ^^^ m) L) := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,hb⟩ := hv w hw
  exact ⟨hn,h0,h1,descendUnary hn hb step⟩

def keeps (S : Finset Nat) (a : Nat) : Finset (Finset Nat) := {S,S.erase a}

def dropTwo (S : Finset Nat) (a b : Nat) : Finset (Finset Nat) :=
  (keeps S a).biUnion (keeps · b)

def unMoves (m : Nat) (S : Finset Nat) (a : Nat) : Finset Move :=
  let z := a ^^^ m
  if z = 0 ∨ z = m ∨ z ∈ S then ∅ else (keeps S a).image (fun U => (true,z,insert z U))

def biMoves (m : Nat) (S : Finset Nat) (a b : Nat) (d : Bool) : Finset Move :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = m ∨ z ∈ S then ∅
  else (dropTwo S a b).image (fun U => (false,z,insert z U))

def moves (m : Nat) (S : Finset Nat) : Finset Move :=
  S.biUnion (unMoves m S) ∪ S.biUnion (fun a => S.biUnion (fun b => Finset.univ.biUnion (biMoves m S a b)))

private theorem keepMem (a : Nat) (V : Finset Nat) : V ∈ keeps (insert a V) a := by
  by_cases h : a ∈ V <;> simp [keeps,h]

private theorem dropMem (a b : Nat) (V : Finset Nat) : V ∈ dropTwo (insert a (insert b V)) a b :=
  Finset.mem_biUnion.mpr ⟨insert b V,keepMem a _,keepMem b _⟩

private theorem fresh {m z : Nat} {S : Finset Nat} (h : z ∉ C m (S : Set Nat)) :
    ¬ (z = 0 ∨ z = m ∨ z ∈ S) := by
  rintro (rfl|rfl|hs)
  · exact h (Or.inr (Or.inl rfl))
  · exact h (Or.inr (Or.inr rfl))
  · exact h (Or.inl hs)

private theorem unMem {m a : Nat} {V : Finset Nat}
    (good : a ^^^ m ∉ C m (insert a V : Finset Nat)) :
    (true,a ^^^ m,insert (a ^^^ m) V) ∈ moves m (insert a V) := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨a,by simp,?_⟩
  simp only [unMoves,if_neg (fresh good)]
  exact Finset.mem_image.mpr ⟨V,keepMem a _,rfl⟩

private theorem biMem {m a b : Nat} {d : Bool} {V : Finset Nat} (ne : a ≠ b)
    (good : op d a b ∉ C m (insert a (insert b V) : Finset Nat)) :
    (false,op d a b,insert (op d a b) V) ∈ moves m (insert a (insert b V)) := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨a,by simp,Finset.mem_biUnion.mpr ⟨b,by simp,Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,?_⟩⟩⟩
  simp only [biMoves,if_neg (not_or.mpr ⟨ne,fresh good⟩)]
  exact Finset.mem_image.mpr ⟨V,dropMem a b _,rfl⟩

def Necessary (m T quota cap : Nat) (S : Finset Nat) (L : List Credit) : Prop :=
  ∃ k ≤ cap, ∃ t ≤ quota, Min Z0 m T k t S ∧ valid m T quota S L

def nextQuota (u : Nat) (un : Bool) : Nat := if un then 0 else u

theorem descend {m T k u : Nat} {S : Finset Nat} {L : List Credit}
    (hu : u ≤ 1) (no : T ∉ S) (h : Necessary m T u (k+1) S L) :
    ∃ p ∈ moves m S, (p.1 = true → u = 1) ∧
        Necessary m T (nextQuota u p.1) k p.2.2 (advance S p.2.1 L) := by
  obtain ⟨q,hq,t,ht,⟨run,small⟩,hv⟩ := h
  cases run with
  | stop => exact False.elim (no (by simp))
  | @un l v a V tail =>
    have step : Un m a (insert a V) (insert (a ^^^ m) V) := ⟨V,rfl,rfl⟩
    have ub : u = 1 := by omega
    subst u
    exact ⟨_,unMem (step.fresh tail small),fun _ => rfl,
      l,by omega,v,by change v ≤ 0; omega,step.min tail small,validUn hv step⟩
  | @bi l v d a b V ne perm tail =>
    have step : Bi Z0 d a b (insert a (insert b V)) (insert (op d a b) V) := ⟨ne,V,rfl,rfl,perm⟩
    exact ⟨_,biMem ne (step.fresh tail small),by simp,
      l,by omega,_,ht,step.min tail small,validBi hv step⟩

end PaidStep

namespace CreditStart

open OneNotParam.Table124760 OneNotParam.Projection124760
open CounterCore PaidStep PaidOracle
open RootGlue

def Fits (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  let rows := rectRows c.yes c.no
  n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (M60 &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ x ∈ S, Available c.machine.bank.toFinset (pack rows (x &&& n))

def quickFits (S : Finset Nat) (c : Chart) : Prop :=
  let n := c.area
  n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n ∧
  648 = 648 ∧ FastRectangle.value c.yes c.no n = M2 ∧ FastRectangle.value c.yes c.no (M60 &&& n) = M60 ∧
  c.machine.bank.Nodup ∧ ∀ x ∈ S, Available c.machine.bank.toFinset (FastRectangle.value c.yes c.no (x &&& n))

instance (S : Finset Nat) (c : Chart) : Decidable (Fits S c) := by
  letI : Decidable (quickFits S c) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits S c)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

def entries (cs : List Chart) : List Credit :=
  cs.map fun c => (c.area,c.machine.cap + 1)

theorem prepare {cs : List Chart} {S : Finset Nat} (ok : ∀ c ∈ cs, Fits S c) :
    valid M2 M60 1 S (entries cs) := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  obtain ⟨hn,h0,h1,len,mask,goal,nd,inputs⟩ := ok c hc
  refine ⟨hn,h0,h1,?_⟩
  exact start (rectRows c.yes c.no) c.machine.bank c.machine.positives c.machine.negatives
    len mask goal nd inputs c.machine.certified

theorem noBuild {cap : Nat} {xs : List Nat} (nd : xs.Nodup)
    (subsets : ∀ l ∈ xs.sublists.filter (rootAt cap), l = xs)
    (closed : ¬ live bopP uopP M60 cap true xs.toFinset) :
    ¬ build bopP uopP M60 cap true xs.toFinset := by
  intro hb
  obtain ⟨S,hS,run⟩ := compress hb
  let l := xs.filter fun x => decide (x ∈ S)
  have ln := nd.filter (fun x => decide (x ∈ S))
  change l.Nodup at ln
  have leq : l.toFinset = S := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hS h),h⟩⟩
  have hr : live bopP uopP M60 cap true l.toFinset := leq ▸ run
  have hc : l.length ≤ cap+1 := by rw [← List.toFinset_card_of_nodup ln]; exact live_card hr
  have nonempty : l.isEmpty = false := by
    cases e : l
    · exfalso
      have c := ncuts1_of_live hr
      rw [e,ncuts_nil] at c
      exact hM60_proper.1 c.symm
    · rfl
  have root : rootAt cap l = true := by
    unfold rootAt
    simp only [nonempty,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq]
    refine ⟨⟨hc,?_⟩,?_⟩
    · cases he : Nat.beq l.length (cap+1)
      · exact ncuts1_of_live hr
      · exact ncuts0_of_live ln hr (Or.inr (Nat.beq_eq.mp he))
    · split_ifs with h
      · exact disjPair_of_live ln hr h
      · rfl
  have hsub : l ∈ xs.sublists := List.mem_sublists.mpr List.filter_sublist
  exact closed (subsets l (List.mem_filter.mpr ⟨hsub,root⟩) ▸ hr)

theorem original {s m cap : Nat} {ys ns xs : List Nat}
    (fit : ChartGlue.Fits s m cap ys ns xs)
    (stop : ¬ build bopP uopP M60 cap true xs.toFinset) : obligation s := by
  intro k hk t ht h
  obtain ⟨hn,h0,h1,save,len,mask,tar,_,inputs⟩ := fit
  obtain ⟨q,u,hq,hu,sol⟩ := h.const hn h0 h1
  apply stop
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask tar sol (hu.trans ht) xs.toFinset
  rintro x (⟨v,hv,rfl⟩ | hx)
  · exact inputs v hv
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero _)
    · have eq : x = m := hx
      exact Or.inr (Or.inl (eq ▸ mask))

end CreditStart

namespace LiveCredit

open OneNotParam.Projection124760
open OneNotParam.Table124760
open PaidOracle

private theorem binaryOp {a b z : Nat} (mem : z ∈ bopP a b) :
    ∃ d, z = op d a b := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp mem).1 with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,Finset.mem_singleton.mp h⟩

theorem savings {n k : Nat} {flag : Bool} {S : Finset Nat}
    (hn : n &&& M2 = n) (nz : M60 &&& n ≠ 0) (no : M60 &&& n ≠ n)
    (run : live bopP uopP M60 k flag S) :
    ∃ q v, q + (S.filter (Cst n)).card ≤ k ∧ v ≤ (if flag then 1 else 0) ∧
      Sol Z0 n (M60 &&& n) q v (C n (Im n S)) := by
  induction k generalizing flag S with
  | zero =>
    change S = {M60} at run
    subst S
    refine ⟨0,0,?_,Nat.zero_le _,.done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]
    · simp
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact fun hc => hc.elim nz no
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ne,z,hz,fresh,U,heq,tail⟩
      | ⟨hf,a,ha,z,hz,fresh,U,heq,tail⟩
    · obtain ⟨q,v,hq,hv,hs⟩ := ih skip
      exact ⟨q,v,by omega,hv,hs⟩
    · obtain ⟨d,rfl⟩ := binaryOp hz
      subst S
      have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
        ⟨ne,U,rfl,rfl,al0 d a b⟩
      obtain ⟨q,v,hq,hv,hs⟩ := ih tail
      have newWord : op d a b ∉ U := fun h => fresh (by simp [h])
      have count : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      have ca := Finset.card_insert_le a (U.filter (Cst n))
      have cb := Finset.card_insert_le b (U.filter (Cst n))
      by_cases ac : Cst n a
      · refine ⟨q,v,?_,hv,step.kill (Or.inl ac) hs⟩
        rw [Finset.filter_insert,ite_eq_left ac,Finset.filter_insert]
        by_cases bc : Cst n b
        · rw [ite_eq_left bc]
          rw [Finset.filter_insert,ite_eq_left (op_cst2 d ac bc),
            Finset.card_insert_of_notMem (by simp [newWord])] at hq
          have := Finset.card_insert_le a (insert b (U.filter (Cst n)))
          omega
        · rw [ite_eq_right bc]
          omega
      · rw [Finset.filter_insert,ite_eq_right ac,Finset.filter_insert]
        by_cases bc : Cst n b
        · refine ⟨q,v,?_,hv,step.kill (Or.inr bc) hs⟩
          rw [ite_eq_left bc]
          omega
        · refine ⟨q+1,v,?_,hv,step.im hs⟩
          rw [ite_eq_right bc]
          omega
    · subst flag
      have eq : z = a ^^^ M2 := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1).trans (Nat.xor_comm _ _)
      subst z
      subst S
      have step : Un M2 a (insert a U) (insert (a ^^^ M2) U) := ⟨U,rfl,rfl⟩
      obtain ⟨q,v,hq,hv,hs⟩ := ih tail
      have count : (U.filter (Cst n)).card ≤ ((insert (a ^^^ M2) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      by_cases ac : Cst n a
      · refine ⟨q,v,?_,by simpa using Nat.le_trans hv (by decide : 0 ≤ 1),step.kill hn ac hs⟩
        rw [Finset.filter_insert,ite_eq_left ac]
        have := Finset.card_insert_le a (U.filter (Cst n))
        omega
      · refine ⟨q+1,v+1,?_,by simpa using Nat.succ_le_succ hv,step.im hn hs⟩
        rw [Finset.filter_insert,ite_eq_right ac]
        omega

theorem rejects {n bound cap quota : Nat} {flag : Bool} {S : Finset Nat}
    (hn : n &&& M2 = n) (nz : M60 &&& n ≠ 0) (no : M60 &&& n ≠ n)
    (limit : (if flag then 1 else 0) ≤ quota)
    (localBound : Strong n M60 bound quota S)
    (cut : cap < bound + (S.filter (Cst n)).card) :
    ¬ live bopP uopP M60 cap flag S := by
  intro run
  obtain ⟨q,v,hq,hv,hs⟩ := savings hn nz no run
  exact localBound q (by omega) v (le_trans hv limit) hs

structure Chart where
  area : Nat
  rows : List Nat
  machine : CounterCore.Machine
  submask : area &&& M2 = area
  nonzero : M60 &&& area ≠ 0
  nonfull : M60 &&& area ≠ area
  length : rows.length = 648
  mask : pack rows area = M2
  target : pack rows (M60 &&& area) = M60
  unique : machine.bank.Nodup

def Chart.applies (c : Chart) (cap : Nat) (S : Finset Nat) : Prop :=
  cap ≤ c.machine.cap + (S.filter (Cst c.area)).card ∧
  ∀ v ∈ S, Available c.machine.bank.toFinset (pack c.rows (v &&& c.area))

instance (c : Chart) (cap : Nat) (S : Finset Nat) : Decidable (c.applies cap S) := by
  unfold Chart.applies
  infer_instance

theorem Chart.excludes (c : Chart) {cap : Nat} {flag : Bool} {S : Finset Nat}
    (fit : c.applies cap S) : ¬ live bopP uopP M60 cap flag S := by
  have bound := PaidOracle.start c.rows c.machine.bank c.machine.positives c.machine.negatives
    c.length c.mask c.target c.unique fit.2 c.machine.certified
  exact rejects c.submask c.nonzero c.nonfull (by cases flag <;> decide) bound (by
    have := fit.1
    omega)

def keep (charts : List Chart) (cap : Nat) (S : Finset Nat) : Bool :=
  !(charts.any fun chart => decide (chart.applies cap S))

theorem kept {charts : List Chart} {cap : Nat} {flag : Bool} {S : Finset Nat}
    (h : live bopP uopP M60 cap flag S) : keep charts cap S = true := by
  unfold keep
  cases hit : charts.any (fun chart => decide (chart.applies cap S))
  · rfl
  · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hit
    exact False.elim (c.excludes (of_decide_eq_true hc) h)

end LiveCredit

namespace EmitCredit

open OneNotParam.Projection124760 OneNotParam.Table124760
open PaidOracle ChainWide

abbrev Credit := Nat × Nat
def quota (flag : Bool) : Nat := if flag then 1 else 0

def Sane (n : Nat) : Prop := n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n

def Valid (flag : Bool) (ws : List Nat) (credits : List Credit) :=
  ∀ e ∈ credits, Sane e.1 ∧ Strong e.1 M60 e.2 (quota flag) ws.toFinset

def accepts (cap : Nat) (ws : List Nat) (credits : List Credit) : Bool :=
  credits.all fun e => decide (e.2 + (ws.toFinset.filter (Cst e.1)).card ≤ cap)

theorem accepted {cap : Nat} {flag : Bool} {ws : List Nat} {credits : List Credit}
    (valid : Valid flag ws credits) (h : live bopP uopP M60 cap flag ws.toFinset) :
    accepts cap ws credits = true := by
  apply List.all_eq_true.mpr
  intro e he
  apply decide_eq_true
  by_contra! no
  obtain ⟨⟨hn,nz,nf⟩,lower⟩ := valid e he
  exact LiveCredit.rejects hn nz nf le_rfl lower no h

def fresh (p c : List Nat) := c.filter fun w => !p.contains w

def free (p : List Nat) (n w : Nat) : Bool :=
  let v := w &&& n
  v == 0 || v == n || p.any (fun x => x &&& n == v)

theorem freeProof {p n w} (h : free p n w = true) : FreeOn n w p.toFinset := by
  unfold free at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (h | h) | ⟨v,hv,eq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨v,List.mem_toFinset.mpr hv,eq⟩)

private theorem zeroStrong (n quota : Nat) (s : Finset Nat) : Strong n M60 0 quota s :=
  fun _ h => (Nat.not_lt_zero _ h).elim

private theorem subfree {p c : List Nat} {n : Nat}
    (h : (fresh p c).all (free p n) = true) :
    C n (Im n c.toFinset) ⊆ C n (Im n p.toFinset) := by
  rintro v (⟨w,hw,rfl⟩ | fixed)
  · by_cases prior : w ∈ p
    · exact Im_mem (List.mem_toFinset.mpr prior)
    · have mem : w ∈ fresh p c := List.mem_filter.mpr ⟨List.mem_toFinset.mp hw,by simp [prior]⟩
      exact inStock (freeProof (List.all_eq_true.mp h _ mem))
  · exact Or.inr fixed

private theorem subsingle {p c : List Nat} {z : Nat} (one : fresh p c = [z]) :
    c.toFinset ⊆ insert z p.toFinset := by
  intro w wh
  by_cases prior : w ∈ p
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr prior)
  · have mem : w ∈ fresh p c := List.mem_filter.mpr ⟨List.mem_toFinset.mp wh,by simp [prior]⟩
    rw [one,List.mem_singleton] at mem
    exact Finset.mem_insert.mpr (Or.inl mem)

def generated (parent child : Bool) (p : List Nat) (z : Nat) : Bool :=
  (parent && !child && p.any (fun a => z == (a ^^^ M2))) ||
  p.any (fun a => p.any (fun b => z == (a &&& b) || z == (a ||| b)))

def Emitted (parent child : Bool) (p : List Nat) (z : Nat) : Prop :=
  (parent = true ∧ child = false ∧ ∃ a ∈ p, z = a ^^^ M2) ∨
  ∃ d, ∃ a ∈ p, ∃ b ∈ p, z = op d a b

theorem emitted {parent child p z} (h : generated parent child p z = true) :
    Emitted parent child p z := by
  unfold generated at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨a,b⟩,rest⟩ | ⟨a,ha,b,hb,rest⟩
  · exact Or.inl ⟨a,b,rest⟩
  · rcases rest with e | e
    · exact Or.inr ⟨false,a,ha,b,hb,e⟩
    · exact Or.inr ⟨true,a,ha,b,hb,e⟩

private theorem pay {parent child p c z n bound} (sane : Sane n)
    (le : quota child ≤ quota parent) (one : fresh p c = [z])
    (gate : Emitted parent child p z) (prior : Strong n M60 bound (quota parent) p.toFinset) :
    Strong n M60 (bound-1) (quota child) c.toFinset := by
  intro q hq u hu run
  have sub := subsingle one
  rcases gate with ⟨rfl,rfl,a,ha,rfl⟩ | ⟨d,a,ha,b,hb,rfl⟩
  · apply prior (q+1) (by omega) (u+1) (by simp [quota] at hu ⊢; omega)
    refine .un (Im_mem (List.mem_toFinset.mpr ha))
      (run.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
    rw [and_neg sane.1]
    exact Or.inl rfl
  · apply prior (q+1) (by omega) u (hu.trans le)
    refine .bi (d := d) (Im_mem (List.mem_toFinset.mpr ha)) (Im_mem (List.mem_toFinset.mpr hb)) (al0 d _ _)
      (run.mono le_rfl le_rfl (C_Im_sub sub ?_ (Set.subset_insert _ _)))
    rw [and_op]
    exact Or.inl rfl

def clear (credits : List Credit) : List Credit := credits.map fun e => (e.1,0)

def price (p missing : List Nat) (paid : Bool) (e : Credit) : Credit :=
  (e.1, if missing.all (free p e.1) then e.2 else if paid then e.2-1 else 0)

def advance (parent child : Bool) (p c : List Nat) (credits : List Credit) : List Credit :=
  if child && !parent then clear credits else
  let missing := fresh p c
  match missing with
  | [] => credits
  | [z] =>
    if generated parent child p z then credits.map (price p missing true)
    else credits.map (price p missing false)
  | more => credits.map (price p more false)

private theorem quant {parent child : Bool} (x : (child && !parent) = false) :
    quota child ≤ quota parent := by cases parent <;> cases child <;> simp_all [quota]

private theorem retained {parent child p c n bound}
    (le : quota child ≤ quota parent) (noop : (fresh p c).all (free p n) = true)
    (prior : Strong n M60 bound (quota parent) p.toFinset) :
    Strong n M60 bound (quota child) c.toFinset :=
  fun q hq u hu run => prior q hq u (hu.trans le) (run.mono le_rfl le_rfl (subfree noop))

private theorem priced {parent child p c credits} (valid : Valid parent p credits)
    (le : quota child ≤ quota parent) (bought : Bool)
    (ok : bought = true → ∃ z, fresh p c = [z] ∧ Emitted parent child p z) :
    Valid child c (credits.map (price p (fresh p c) bought)) := by
  intro e mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sane,prev⟩ := valid v hv
  refine ⟨sane,?_⟩
  change Strong v.1 M60 (if (fresh p c).all (free p v.1) then v.2 else if bought then v.2-1 else 0) (quota child) c.toFinset
  cases h : (fresh p c).all (free p v.1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases bought
    · exact zeroStrong _ _ _
    · obtain ⟨z,one,gate⟩ := ok rfl
      exact pay sane le one gate prev
  · exact retained le h prev

theorem advanced {parent child p c credits} (valid : Valid parent p credits) :
    Valid child c (advance parent child p c credits) := by
  unfold advance
  cases hq : child && !parent
  · have le := quant hq
    cases hx : fresh p c with
    | nil =>
      intro e he
      obtain ⟨sane,prev⟩ := valid e he
      exact ⟨sane,retained le (by rw [hx]; rfl) prev⟩
    | cons z rest =>
      cases rest with
      | nil =>
        cases h : generated parent child p z
        · simpa [hx,h] using priced (c := c) valid le false (by simp)
        · simpa [hx,h] using priced valid le true (fun _ => ⟨z,hx,emitted h⟩)
      | cons head tail =>
        simpa [hx] using priced (c := c) valid le false (by simp)
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact ⟨(valid v hv).1,zeroStrong _ _ _⟩

def scan (a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,credits => accepts 0 ws credits && nopt 0 u ws
  | 1,u,ws,credits => accepts 1 ws credits && nopt 1 u ws
  | k+2,u,ws,credits =>
    if !accepts (k+2) ws credits then false else
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1)
        (fun c => scan a b (k+1) true c (advance u true ws c credits))
        (fun c => scan a b (k+1) false c (advance u false ws c credits)) ws

theorem complete (a b k : Nat) {u : Bool} {ws : List Nat} {credits : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws credits) :
    scan a b k u ws credits = true := by
  induction k generalizing u ws credits with
  | zero => simpa [scan,accepted valid h] using nopt_complete 0 u ws nd h
  | succ k ih =>
    cases k with
    | zero => simpa [scan,accepted valid h] using nopt_complete 1 u ws nd h
    | succ k =>
      rw [scan,accepted valid h]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact nopt_complete _ _ _ nd h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run⟩ := step_kidsL nd h goal
          simp only [Bool.or_eq_true, List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          cases c with
          | mk used bank =>
            cases used <;> exact ih nd' run (advanced valid)

end EmitCredit

namespace Fast3039Five
open CreditStart CounterCore CreditWords
open OneNotParam.Table124760 OneNotParam.Projection124760
def bank := pool 9 11 [12316,38144,114784,147465,524370,676,3587]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Machine := ⟨5,7,7,pool 5 7 [266,532,706,2177,3096],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Machine := ⟨4,8,6,pool 4 8 [164,450,522,2305,3084],FastStream.checked (by decide +kernel)⟩
def book : List Chart := [⟨packed 9 11 888802,[88,11,77,66,55],[333,326,325,334,324,331,330],c0⟩,⟨packed 9 11 802710,[88,11,77,44,22],[333,326,325,334,324,328,327],c0⟩,⟨packed 9 11 409485,[88,0,77,33,22],[333,326,325,332,324,328,327],c0⟩,⟨packed 9 11 1035587,[88,66,0,11],[333,332,331,329,330,334,326,325],c1⟩,⟨packed 9 11 1044824,[88,66,33,44],[333,332,331,329,330,334,328,327],c1⟩]
def credits := entries book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ready : EmitCredit.Valid true bank credits := by
  have started : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨hn,h0,h1,c⟩ := started e he
  exact ⟨⟨hn,h0,h1⟩,c⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem final (stop : ¬ live bopP uopP M60 10 true bank.toFinset) : RootGlue.obligation 3039 :=
  original (m := 64340868800) (cap := 10) (ys := [7,11,12,13,17,24,29,30,33])
    (ns := [6,9,10,15,16,25,27,28,31,34,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) stop)
end Fast3039Five
namespace Fast3039Five
open EmitCredit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem denied : scan 9 11 10 true bank credits = false := by decide +kernel
theorem closed : RootGlue.obligation 3039 := by
  apply final
  intro h
  have yes := complete 9 11 10 (by decide +kernel : bank.Nodup) h ready
  rw [denied] at yes
  cases yes
end Fast3039Five

namespace QuickRegions

open CounterCore

structure Region (M : Nat) (S : Finset Nat) where
  target : Nat
  chart : Chart
  fit : Fits M target S chart

theorem changeTarget {M T : Nat} {S : Finset Nat} (r : Region M S)
    (eq : T &&& r.chart.area = r.target &&& r.chart.area) : Case M T S := by
  intro k hk t ht h
  apply chartRulesOut (c := r.chart) _ hk ht h
  unfold Fits
  dsimp only
  rw [eq]
  exact r.fit

end QuickRegions

namespace K3_3_140_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 516096 49932,word 8064 99864,word 524161 332880,word 516096 399456]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 3 6 6 bank = true := by decide +kernel
def machine : Machine := ⟨3,6,6,bank,checked⟩
end K3_3_140_2_2_6

namespace K3_3_142_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 65473 135300,word 63488 405900,word 1984 1353000,word 2031616 1623600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_142_2_2_6

namespace K3_3_206_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 131041 279620,word 7680 838860,word 2088960 1118480,word 480 1677720]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_206_2_2_6

namespace K3_3_213_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 7680 838860,word 2088960 1118480,word 480 1677720,word 1973760 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_213_2_2_6

namespace K3_3_285_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 130560 279620,word 1966560 279620,word 1966080 1677720,word 122880 838861]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_285_2_2_6

namespace K3_3_405_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 1966560 559240,word 7680 838860,word 2088960 1118480,word 130560 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_405_2_2_6

namespace K3_4_1580_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 536838144 1082196484,word 536870657 4328785936,word 4161536 15150750776,word 32512 43287859360,word 68715282432 51945431232]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := by decide +kernel
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_1580_2_3_7

namespace K3_4_1849_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 66571993088 13300543884,word 2095104 26601087768,word 68717379584 35468117024,word 1984 53202175536,word 2082406400 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := by decide +kernel
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_1849_2_3_7

namespace Regions3839
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,558482096648,1116964193296,2233928386592]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 2181570690 then 139620524162 else if x = 8726282760 then 558482096648 else if x = 17452565520 then 1116964193296 else if x = 34905131040 then 2233928386592 else x


open QuickRegions

def r0 : Region 4398046511103 wide.toFinset :=
  ⟨14514288807,⟨2652152269184,[20,32,11,7,19],[38,8,41,23,35,37,31],K3_4_1580_2_3_7.machine⟩,by decide +kernel⟩
def r1 : Region 4398046511103 wide.toFinset :=
  ⟨151953242279,⟨2652779839488,[32,37,29],[38,26,25,31,41,35],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r2 : Region 4398046511103 wide.toFinset :=
  ⟨289392195751,⟨2543251095552,[38,20,29,24,18],[26,41,23,36],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r3 : Region 4398046511103 wide.toFinset :=
  ⟨358111672487,⟨2543241398592,[38,36,11,29,24],[41,8,6,26],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r4 : Region 4398046511103 wide.toFinset :=
  ⟨426831149223,⟨488669970432,[38,37,24,32,30],[36,26,25,31],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r5 : Region 4398046511103 wide.toFinset :=
  ⟨495550625959,⟨2652142307712,[38,32,11,37,7],[8,41,35,31],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r6 : Region 4398046511103 wide.toFinset :=
  ⟨564270102695,⟨3023668513536,[20,39,11],[38,8,9,21,41,23],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r7 : Region 4398046511103 wide.toFinset :=
  ⟨839148009639,⟨893571301389,[38,39,24,2,0],[36,26,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r8 : Region 4398046511103 wide.toFinset :=
  ⟨907867486375,⟨962072675214,[38,39,7,2,1],[37,8,9,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r9 : Region 4398046511103 wide.toFinset :=
  ⟨1114025916583,⟨1535450809728,[32,40,7],[38,8,10,34,37,31],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r10 : Region 4398046511103 wide.toFinset :=
  ⟨1251464870055,⟨1535450808342,[2,32,40,37,1],[38,4,34,31],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r11 : Region 4398046511103 wide.toFinset :=
  ⟨1388903823527,⟨1443461333013,[38,40,24,2,0],[36,26,28,4],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r12 : Region 4398046511103 wide.toFinset :=
  ⟨1457623300263,⟨1511828489622,[38,40,7,2,1],[37,8,10,4],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r13 : Region 4398046511103 wide.toFinset :=
  ⟨1663781730471,⟨1954210119708,[32,2,40,39,33],[38,34,4,3],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r14 : Region 4398046511103 wide.toFinset :=
  ⟨2213537544359,⟨2652152266752,[20,32,41,19],[38,23,35,37,31],K3_3_142_2_2_6.machine⟩,by decide +kernel⟩
def r15 : Region 4398046511103 wide.toFinset :=
  ⟨2350976497831,⟨2652152266752,[20,32,41,37,19],[38,23,35,31],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r16 : Region 4398046511103 wide.toFinset :=
  ⟨2488415451303,⟨2652142307712,[38,32,7,41,11],[8,37,31,35],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r17 : Region 4398046511103 wide.toFinset :=
  ⟨2694573881511,⟨977105060736,[38,32,37,7,33],[8,31,39,9],K3_3_285_2_2_6.machine⟩,by decide +kernel⟩
def r18 : Region 4398046511103 wide.toFinset :=
  ⟨2763293358247,⟨3023668510764,[2,20,39,41,5],[38,3,21,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r19 : Region 4398046511103 wide.toFinset :=
  ⟨3244329695399,⟨2652779841920,[38,32,37,7,41,11,29],[8,26,25,31,35],K3_4_1849_2_3_7.machine⟩,by decide +kernel⟩
def r20 : Region 4398046511103 wide.toFinset :=
  ⟨3313049172135,⟨3573426421812,[2,20,40,41,5],[38,4,22,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20]
def ids : List Nat := [0,0,1,1,2,3,4,5,6,6,1,1,7,8,4,5,9,9,10,10,11,12,4,5,13,13,10,10,7,8,4,5,14,14,15,15,16,16,4,17,18,18,15,15,7,8,4,19,20,20,10,10,11,12,4,17,13,13,10,10,7,8,4,19]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 64, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close : obligation 3839 := by
  apply extendCases 3839 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  exact changeTarget (region b.val) (cover b (by simp [exceptions]))

end Regions3839

namespace K3_3_212_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 2033600 135300,word 1984 811800,word 2095104 1082400,word 2097089 1623600]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_212_2_2_6

namespace K3_4_1337_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 135291469824 13089424140,word 33546240 26178848280,word 8064 87262827600,word 137405399040 104715393120,word 33030144 100352251741]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_1337_2_3_7

namespace K3_4_2668_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2114445312 4363141380,word 135291477888 17452565520,word 33546240 26178848280,word 137405923201 69810262080,word 137405399040 104715393120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_2668_2_3_7

namespace Regions3967
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,4363141380,283604189704,17452565520,584660944928]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 8726282760 then 283604189704 else if x = 34905131040 then 584660944928 else x


open QuickRegions

def r0 : Region 1099511627775 wide.toFinset :=
  ⟨14514288807,⟨756510623936,[19,7,24,18,29,11],[37,25,36,6,39,23],K3_4_2668_2_3_7.machine⟩,by decide +kernel⟩
def r1 : Region 1099511627775 wide.toFinset :=
  ⟨83233765543,⟨492847497920,[7,33,36,30],[37,31,38,9,6],K3_3_212_2_2_6.machine⟩,by decide +kernel⟩
def r2 : Region 1099511627775 wide.toFinset :=
  ⟨151953242279,⟨492847497227,[37,1,33,30,0],[31,38,3,36],K3_3_405_2_2_6.machine⟩,by decide +kernel⟩
def r3 : Region 1099511627775 wide.toFinset :=
  ⟨220672719015,⟨492847497920,[37,7,33,36,30],[31,38,9,6],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r4 : Region 1099511627775 wide.toFinset :=
  ⟨289392195751,⟨481220887232,[7,38,24],[37,25,27,9,36,6],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r5 : Region 1099511627775 wide.toFinset :=
  ⟨358111672487,⟨481036337867,[1,7,38,36,0],[37,3,9,6],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r6 : Region 1099511627775 wide.toFinset :=
  ⟨426831149223,⟨481220886539,[37,38,24,1,0],[36,25,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r7 : Region 1099511627775 wide.toFinset :=
  ⟨495550625959,⟨962777317418,[37,38,29,1,5],[39,25,27,3],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r8 : Region 1099511627775 wide.toFinset :=
  ⟨564270102695,⟨1007180840960,[19,39,33],[37,31,35,23,38,21],K3_3_140_2_2_6.machine⟩,by decide +kernel⟩
def r9 : Region 1099511627775 wide.toFinset :=
  ⟨701709056167,⟨793504382976,[37,39,30,19,18],[36,31,35,23],K3_3_213_2_2_6.machine⟩,by decide +kernel⟩
def r10 : Region 1099511627775 wide.toFinset :=
  ⟨839148009639,⟨962083684394,[1,19,38,39,5],[37,3,21,23],K3_3_206_2_2_6.machine⟩,by decide +kernel⟩
def r11 : Region 1099511627775 wide.toFinset :=
  ⟨1045306439847,⟨1007885484032,[37,19,38,33,39,29],[31,25,27,21,35,23],K3_4_1337_2_3_7.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11]
def ids : List Nat := [0,1,2,3,4,5,6,7,8,8,9,3,10,5,6,11]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 16, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close : obligation 3967 := by
  apply extendCases 3967 16 1099511627775 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  exact changeTarget (region b.val) (cover b (by simp [exceptions]))

end Regions3967

namespace K3_3_204_2_3_6
open CounterCore ChainWide

def bank : List Nat := [word 2031616 405900,word 1984 811800,word 2095104 1082400,word 2097089 1623600,word 65472 2029501]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := by decide +kernel
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_204_2_3_6

namespace K3_3_206_2_3_6
open CounterCore ChainWide

def bank : List Nat := [word 131041 279620,word 7680 838860,word 2088960 1118480,word 480 1677720,word 130560 1957341]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := by decide +kernel
def machine : Machine := ⟨5,4,6,bank,checked⟩
end K3_3_206_2_3_6

namespace K3_4_2131_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182605824 5410982420,word 536838144 6493178904,word 32512 19479536712,word 68182605824 60603003104,word 68719443969 67096182009,word 532676608 33548091005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := by decide +kernel
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_2131_3_3_7

namespace K3_4_2387_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 135291469824 21815706900,word 33546240 26178848280,word 8064 43631413800,word 137405399040 104715393120,word 137438945281 130894241401,word 33030144 65447120701]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 7 bank = true := by decide +kernel
def machine : Machine := ⟨6,6,7,bank,checked⟩
end K3_4_2387_3_3_7

namespace K3_4_3239_3_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2080438272 8867029256,word 67043328 13300543884,word 2033600 35468117024,word 68652367872 53202175536,word 66637004800 66502719421,word 68719411201 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := by decide +kernel
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_3239_3_3_7

namespace Regions4095
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def stretch (x : Nat) : Nat :=
  if x = 63 then 68719476799 else if x = 4032 then 137438957504 else if x = 258048 then 274878164992 else if x = 16515072 then 549772328960 else if x = 1056964608 then 1100568592384 else if x = 67645734912 then 2266668990464 else x


open QuickRegions

def r0 : Region 4398046511103 wide.toFinset :=
  ⟨151953242279,⟨1305753944389,[37,2,0,24],[36,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r1 : Region 4398046511103 wide.toFinset :=
  ⟨220672719015,⟨2414845362761,[36,37,33,30,0],[41,3,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r2 : Region 4398046511103 wide.toFinset :=
  ⟨426831149223,⟨2621003829824,[38,37,33,30,12],[41,15,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r3 : Region 4398046511103 wide.toFinset :=
  ⟨564270102695,⟨1787302774976,[39,19,18,7,11,24,29],[23,37,6,40,25],K3_4_3239_3_3_7.machine⟩,by decide +kernel⟩
def r4 : Region 4398046511103 wide.toFinset :=
  ⟨701709056167,⟨2895884059200,[39,37,33,30,18],[41,21,9,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r5 : Region 4398046511103 wide.toFinset :=
  ⟨1114025916583,⟨1305770721670,[40,2,1,7],[36,37,8,26,25],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r6 : Region 4398046511103 wide.toFinset :=
  ⟨1182745393319,⟨3380340588556,[36,40,33,32,2],[41,3,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r7 : Region 4398046511103 wide.toFinset :=
  ⟨1251464870055,⟨1305753944389,[40,37,2,0,24],[36,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r8 : Region 4398046511103 wide.toFinset :=
  ⟨1388903823527,⟨3586499067904,[38,40,33,32,14],[41,15,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r9 : Region 4398046511103 wide.toFinset :=
  ⟨1663781730471,⟨3861380071424,[39,40,33,32,20],[41,21,27,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r10 : Region 4398046511103 wide.toFinset :=
  ⟨2213537544359,⟨2854014681122,[41,5,1,19],[36,39,23,35,31],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r11 : Region 4398046511103 wide.toFinset :=
  ⟨2282257021095,⟨2922734160000,[41,11,7,19],[37,39,23,35,31],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r12 : Region 4398046511103 wide.toFinset :=
  ⟨2419695974567,⟨1511912395072,[37,14,12,24],[38,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r13 : Region 4398046511103 wide.toFinset :=
  ⟨2694573881511,⟨1786791592256,[37,20,18,24],[39,40,26,8,6],K3_3_204_2_3_6.machine⟩,by decide +kernel⟩
def r14 : Region 4398046511103 wide.toFinset :=
  ⟨2763293358247,⟨2854014681122,[39,41,5,1,19],[36,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r15 : Region 4398046511103 wide.toFinset :=
  ⟨2832012834983,⟨2922734160000,[39,41,11,7,19],[37,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r16 : Region 4398046511103 wide.toFinset :=
  ⟨2969451788455,⟨3060173250560,[39,41,17,13,19],[38,23,35,31],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r17 : Region 4398046511103 wide.toFinset :=
  ⟨3244329695399,⟨3894103506944,[39,19,41,33,29],[21,23,31,35,40,25,27],K3_4_2131_3_3_7.machine⟩,by decide +kernel⟩
def r18 : Region 4398046511103 wide.toFinset :=
  ⟨3313049172135,⟨3373797474310,[41,40,1,2,32],[36,31,25,26],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r19 : Region 4398046511103 wide.toFinset :=
  ⟨3381768648871,⟨3473051486336,[40,41,7,11,29],[37,25,31,35],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r20 : Region 4398046511103 wide.toFinset :=
  ⟨3519207602343,⟨1511912395072,[40,37,14,12,24],[38,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r21 : Region 4398046511103 wide.toFinset :=
  ⟨3794085509287,⟨1786791592256,[40,37,20,18,24],[39,26,8,6],K3_3_206_2_3_6.machine⟩,by decide +kernel⟩
def r22 : Region 4398046511103 wide.toFinset :=
  ⟨4343841323175,⟨3894103506944,[39,19,40,29,41,33],[23,21,25,27,31,35],K3_4_2387_3_3_7.machine⟩,by decide +kernel⟩
def regions := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22]
def ids : List Nat := [0,0,0,1,0,0,2,1,3,3,4,1,3,3,2,1,5,6,7,1,8,6,7,1,9,6,7,1,8,6,7,1,10,11,0,12,10,11,0,13,14,15,14,16,14,15,14,17,18,19,7,20,18,19,7,21,14,15,7,20,14,15,7,22]
def region (b : Nat) := regions.getD (ids.getD b 0) r0
def exceptions : List Nat := [0,1,4,5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ b : Fin 64, b.val ∉ exceptions →
    (target36 + 68719476736*b.val) &&& (region b.val).chart.area =
      (region b.val).target &&& (region b.val).chart.area := by decide +kernel

theorem close (other : ∀ b : Fin 64, b.val ∈ exceptions → Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset) : obligation 4095 := by
  apply extendCases 4095 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  by_cases e : b.val ∈ exceptions
  · exact other b e
  · exact changeTarget (region b.val) (cover b e)

end Regions4095

namespace CounterNull

open OneNotParam.Projection124760
open CounterCore RootGlue

def entries := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def copies := (List.range 42).map fun i =>
  if i < 36 && i % 6 == 4 then 36+i/6 else i

def keep : Nat := 4398046511103 ^^^ 17452565520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed : Case 4398046511103 target36 entries.toFinset := by
  intro k hk t ht h
  apply TwinRow.eliminate (n := keep) copies
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

end CounterNull

namespace Double4095
open OneNotParam.Projection124760
open CounterCore ChainWide RootGlue

private def bank0 : List Nat := [word 24 20,word 25 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked0 : goodBank 2 2 3 bank0 = true := by decide +kernel
private def machine0 : Machine := ⟨2, 2, 3, bank0, checked0⟩

private def bank1 : List Nat := [word 24 20,word 24 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked1 : goodBank 2 2 3 bank1 = true := by decide +kernel
private def machine1 : Machine := ⟨2, 2, 3, bank1, checked1⟩

private def bank2 : List Nat := [word 1973760 279620,word 123360 1118480,word 1966080 1677720,word 122880 1677721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked2 : goodBank 5 4 5 bank2 = true := by decide +kernel
private def machine2 : Machine := ⟨5, 4, 5, bank2, checked2⟩

private def bank3 : List Nat := [word 65472 270600,word 2031616 405900,word 2033601 1082400,word 2031616 1623600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked3 : goodBank 4 5 5 bank3 = true := by decide +kernel
private def machine3 : Machine := ⟨4, 5, 5, bank3, checked3⟩

private def bank4 : List Nat := [word 33553920 67372036,word 8556380160 673720360,word 130560 1886417008,word 8589934081 5389762880,word 8589803520 6467715456]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked4 : goodBank 4 8 6 bank4 = true := by decide +kernel
private def machine4 : Machine := ⟨4, 8, 6, bank4, checked4⟩

private def bank5 : List Nat := [word 4194048 1082196484,word 68186799873 8657571872,word 68182605824 19479536712,word 32512 30301501552,word 68719443968 34630287488]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked5 : goodBank 5 7 6 bank5 = true := by decide +kernel
private def machine5 : Machine := ⟨5, 7, 6, bank5, checked5⟩

def wide : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
private def expanded : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,4400228081794,8800456163588,17600912327176,17452565520,35219277219872]
private def stretch (x : Nat) : Nat :=
  if x = 2181570690 then 4400228081794 else if x = 4363141380 then 8800456163588 else if x = 8726282760 then 17600912327176 else if x = 34905131040 then 35219277219872 else x

private structure Piece where
  exampleTarget : Nat
  chart : Chart
  fits : Fits 140737488355327 exampleTarget expanded.toFinset chart

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece0 : Piece :=
  ⟨70658136373415, ⟨74835510165506, [46,1], [42,36], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece1 : Piece :=
  ⟨70451977943207, ⟨74904229642368, [46,7], [42,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece2 : Piece :=
  ⟨70726855850151, ⟨74904229642368, [46,7], [42,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece3 : Piece :=
  ⟨17675419809959, ⟨88029649698824, [44,36], [46,3], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece4 : Piece :=
  ⟨17950297716903, ⟨88029649698824, [44,36], [46,3], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece5 : Piece :=
  ⟨17881578240167, ⟨88235808161792, [44,38], [46,15], machine0⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece6 : Piece :=
  ⟨70658136373415, ⟨79233556676612, [46,2], [43,36], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece7 : Piece :=
  ⟨70451977943207, ⟨105690555222016, [46,11], [45,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece8 : Piece :=
  ⟨70726855850151, ⟨105690555222016, [46,11], [45,37], machine1⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece9 : Piece :=
  ⟨4481280276647, ⟨94637456883722, [42,36,1,33], [46,44,3,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece10 : Piece :=
  ⟨4756158183591, ⟨94637456883722, [42,36,1,33], [46,44,3,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece11 : Piece :=
  ⟨4687438706855, ⟨94843615354880, [42,38,13,33], [46,44,15,41,31], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece12 : Piece :=
  ⟨83852275906727, ⟨85905788371328, [46,42,43,7,32], [37,8,41,31], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece13 : Piece :=
  ⟨110034396543143, ⟨111601009557504, [46,42,45,19,29], [39,23,40,25], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece14 : Piece :=
  ⟨110309274450087, ⟨111601009557504, [46,42,45,19,29], [39,23,40,25], machine2⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece15 : Piece :=
  ⟨35267605854375, ⟨125455994716200, [45,36,5,33], [46,44,3,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece16 : Piece :=
  ⟨35542483761319, ⟨125455994716200, [45,36,5,33], [46,44,3,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece17 : Piece :=
  ⟨35473764284583, ⟨125662153310208, [45,38,17,33], [46,44,15,41,35], machine3⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece18 : Piece :=
  ⟨8879326787751, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece19 : Piece :=
  ⟨9085485217959, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece20 : Piece :=
  ⟨9154204694695, ⟨119984843917696, [43,29,11,7], [46,45,42,40,25,26,37,8], machine4⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece21 : Piece :=
  ⟨83233765543, ⟨99312528834572, [36,33,32,2,14], [46,41,38,44,3,15,43], machine5⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece22 : Piece :=
  ⟨289392195751, ⟨99312528834572, [38,33,32,14,2], [46,41,36,44,15,3,43], machine5⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def piece23 : Piece :=
  ⟨358111672487, ⟨99587409838092, [36,33,32,2,20], [46,41,39,44,3,21,43], machine5⟩, by decide +kernel⟩

private def map1 : List Nat := [21,9,18,9,3,3,3,3,15,9,15,9,3,3,3,3,1,7,1,7,1,7,1,7,1,13,1,13,1,13,1,13]
private def map4 : List Nat := [22,11,19,11,5,5,5,5,17,11,17,11,5,5,5,5,0,6,0,12,0,6,0,12,0,6,0,12,0,6,0,12]
private def map5 : List Nat := [23,10,20,10,4,4,4,4,16,10,16,10,4,4,4,4,2,8,2,8,2,8,2,8,2,14,2,14,2,14,2,14]

private def pieces : List Piece := [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16,piece17,piece18,piece19,piece20,piece21,piece22,piece23]
private def pieceAt (xs : List Nat) (i : Nat) := pieces.getD (xs.getD i 0) piece0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask1 (e : Fin 32) :
    (target36 + 68719476736*1 + 4398046511104*e.val) &&& (pieceAt map1 e.val).chart.area =
    (pieceAt map1 e.val).exampleTarget &&& (pieceAt map1 e.val).chart.area := by
  fin_cases e <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask4 (e : Fin 32) :
    (target36 + 68719476736*4 + 4398046511104*e.val) &&& (pieceAt map4 e.val).chart.area =
    (pieceAt map4 e.val).exampleTarget &&& (pieceAt map4 e.val).chart.area := by
  fin_cases e <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mask5 (e : Fin 32) :
    (target36 + 68719476736*5 + 4398046511104*e.val) &&& (pieceAt map5 e.val).chart.area =
    (pieceAt map5 e.val).exampleTarget &&& (pieceAt map5 e.val).chart.area := by
  fin_cases e <;> decide +kernel

private theorem usePiece (p : Piece) (T : Nat) (eq : T &&& p.chart.area = p.exampleTarget &&& p.chart.area) :
    Case 140737488355327 T expanded.toFinset := by
  intro k hk t ht h
  apply chartRulesOut (c := p.chart) (hk := hk) (ht := ht) (h := h)
  unfold Fits
  dsimp only
  rw [eq]
  exact p.fits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem again (b : Nat)
    (sub : ∀ e : Fin 32, Case 140737488355327 (target36 + 68719476736*b + 4398046511104*e.val) expanded.toFinset) :
    Case 4398046511103 (target36 + 68719476736*b) wide.toFinset := by
  intro k hk t ht h
  obtain ⟨z, hz, hb, run⟩ := ZeroLift.liftMin (m := 140737488355327)
    (by decide +kernel) h stretch (by decide +kernel) (by decide +kernel)
  have im : wide.toFinset.image stretch = expanded.toFinset := by decide +kernel
  rw [im] at run
  have modEq : z % 2^42 = target36 + 68719476736*b := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]
    exact hz
  change z % 4398046511104 = target36 + 68719476736*b at modEq
  have small : z < 32 * 4398046511104 := lt_of_le_of_lt (hb.symm.trans_le Nat.and_le_right) (by decide)
  have hbnd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4398046511104)).2 small
  have eq := Nat.mod_add_div z 4398046511104
  rw [modEq] at eq
  exact sub ⟨z/4398046511104,hbnd⟩ k hk t ht (eq.symm ▸ run)

theorem case1 : Case 4398046511103 (target36 + 68719476736*1) wide.toFinset :=
  again 1 (fun e => usePiece (pieceAt map1 e.val) _ (mask1 e))

theorem case4 : Case 4398046511103 (target36 + 68719476736*4) wide.toFinset :=
  again 4 (fun e => usePiece (pieceAt map4 e.val) _ (mask4 e))

theorem case5 : Case 4398046511103 (target36 + 68719476736*5) wide.toFinset :=
  again 5 (fun e => usePiece (pieceAt map5 e.val) _ (mask5 e))

theorem three (b : Fin 64) (hb : b.val ∈ [1,4,5]) : Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with e | e | e
  · rw [e]; exact case1
  · rw [e]; exact case4
  · rw [e]; exact case5

end Double4095

namespace Join4095

open RootGlue

theorem closed : obligation 4095 := by
  apply Regions4095.close
  intro b hb
  change b.val ∈ (0 :: [1,4,5] : List Nat) at hb
  rcases List.mem_cons.mp hb with hz | hs
  · rw [hz]
    exact CounterNull.closed
  · exact Double4095.three b hs

end Join4095

namespace LeadCases

open RootGlue

def todo : List Nat := [2042,3066,3071,3578,3834,3962,4026,4090]

theorem allClosed (others : ∀ s ∈ todo, obligation s) : ∀ s ∈ supports, obligation s := by
  apply Ledger.finish
  intro s hs
  have partition : ∀ v ∈ Ledger.pending,
      v = 3039 ∨ v = 3839 ∨ v = 3967 ∨ v = 4095 ∨ v ∈ todo := by decide +kernel
  rcases partition s hs with rfl | rfl | rfl | rfl | done
  · exact Fast3039Five.closed
  · exact Regions3839.close
  · exact Regions3967.close
  · exact Join4095.closed
  · exact others s done

end LeadCases

namespace LayerCredit

open OneNotParam.Table124760 ChainWide
open EmitCredit

structure State where
  flag : Bool
  bank : List Nat
  credits : List Credit
deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def passes (a b k : Nat) (s : State) : Bool :=
  accepts k s.bank s.credits && !(kill a b s.bank)

def advanceTo (s : State) (c : Bool × List Nat) : State :=
  ⟨c.1,c.2,advance s.flag c.1 s.bank c.2 s.credits⟩

def children (a b k : Nat) (s : State) : List State :=
  if passes a b (k+1) s then
    ((kidsL s.flag k s.bank).map (advanceTo s)).filter (passes a b k)
  else []

def layer (a b k : Nat) (states : List State) : List State :=
  (states.flatMap (children a b k)).eraseDups

def noGoal (states : List State) : Bool :=
  states.all fun s => !(s.bank == [M60])

def Closed (k : Nat) (states : List State) : Prop :=
  ∀ s ∈ states, s.bank.Nodup → Valid s.flag s.bank s.credits →
    ¬ live bopP uopP M60 k s.flag s.bank.toFinset

theorem passing {a b k : Nat} {s : State} (ok : Valid s.flag s.bank s.credits)
    (run : live bopP uopP M60 k s.flag s.bank.toFinset) : passes a b k s = true := by
  simp only [passes,accepted ok run,noKill run,Bool.not_false,Bool.and_self]

theorem next {a b k : Nat} {s : State} (nd : s.bank.Nodup)
    (valid : Valid s.flag s.bank s.credits) (run : live bopP uopP M60 (k+2) s.flag s.bank.toFinset)
    (notDone : s.bank ≠ [M60]) :
    ∃ c ∈ children a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨c,mem,nd',run'⟩ := step_kidsL nd run notDone
  have v : Valid (advanceTo s c).flag (advanceTo s c).bank (advanceTo s c).credits := advanced valid
  have r : live bopP uopP M60 (k+1) (advanceTo s c).flag (advanceTo s c).bank.toFinset := run'
  refine ⟨advanceTo s c,?_,nd',v,r⟩
  rw [children,passing valid run]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,mem,rfl⟩,passing v r⟩

theorem ofLayer {a b k : Nat} {states : List State} (goal : noGoal states = true)
    (small : Closed (k+1) (layer a b (k+1) states)) : Closed (k+2) states := by
  intro s hs nd valid run
  have ne : s.bank ≠ [M60] := by
    intro eq
    have bad := List.all_eq_true.mp goal s hs
    simp [eq] at bad
  obtain ⟨c,hc,nd',valid',run'⟩ := next (a := a) (b := b) nd valid run ne
  exact small c (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨s,hs,hc⟩)) nd' valid' run'

theorem covered {a b k : Nat} {states known : List State} (goal : noGoal states = true)
    (sub : ∀ x ∈ layer a b (k+1) states, x ∈ known) (small : Closed (k+1) known) :
    Closed (k+2) states :=
  ofLayer goal (fun x hx => small x (sub x hx))

theorem append {k : Nat} {l r : List State} (hl : Closed k l) (hr : Closed k r) :
    Closed k (l ++ r) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (hl s) (hr s)

theorem split {k : Nat} (s : List State) (n : Nat) (left : Closed k (s.take n))
    (right : Closed k (s.drop n)) : Closed k s := by
  have both := append left right
  simpa using both

end LayerCredit

namespace StrictSearch

open OneNotParam.Table124760 OneNotParam.Projection124760
open ChainWide

def speed (a b : Nat) : Nat → Bool → List Nat → Bool
  | 0,u,ws => nopt 0 u ws
  | 1,u,ws => nopt 1 u ws
  | k+2,u,ws =>
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      stepF u (k+1) (speed a b (k+1) true) (speed a b (k+1) false) ws

theorem speed_eq (a b : Nat) (k : Nat) : ∀ u ws, speed a b k u ws = reduced a b k u ws := by
  induction k with
  | zero => intro u ws; rfl
  | succ k ih =>
    cases k with
    | zero => intro u ws; rfl
    | succ k =>
      intro u ws
      rw [speed,reduced]
      by_cases small : k < 2
      · simp [small]
      simp only [small, ↓reduceIte]
      by_cases cut : kill a b ws = true
      · simp [cut]
      simp only [cut, ↓reduceIte, stepF_eq]
      have next : (fun p : Bool × List Nat => bif p.1 then speed a b (k+1) true p.2
          else speed a b (k+1) false p.2) = fun p => reduced a b (k+1) p.1 p.2 := by
        funext p
        obtain ⟨v,w⟩ := p
        cases v <;> simpa using ih _ w
      rw [next]

def test (a b k : Nat) (xs : List Nat) :=
  (xs.sublists.filter (rootAt k)).all fun ws => !speed a b k true ws

theorem tested {a b k xs} (h : test a b k xs = true) : goodBank a b k xs = true := by
  simpa [test,goodBank,speed_eq] using h

end StrictSearch

namespace SparseLayers

open ChainWide LayerCredit
open OneNotParam.Table124760

def bare (a b k : Nat) (ls : List State) : Bool :=
  ls.all fun s => !StrictSearch.speed a b k s.flag s.bank

theorem terminal {a b k : Nat} {ls : List State} (done : bare a b k ls = true) :
    Closed k ls := by
  intro s hs nd _ h
  have val := List.all_eq_true.mp done s hs
  rw [StrictSearch.speed_eq, reducedComplete a b k _ _ nd h] at val
  cases val

def gen (a b k : Nat) (ls : List State) : List State :=
  ls.flatMap (children a b k)

theorem transfer {a b k : Nat} {ss children : List State}
    (finish : noGoal ss = true) (equal : gen a b (k+1) ss = children) (hc : Closed (k+1) children) :
    Closed (k+2) ss := by
  intro s hs nd valid h
  have ng : s.bank ≠ [M60] := by
    intro eq
    have bad := List.all_eq_true.mp finish s hs
    simp [eq] at bad
  obtain ⟨c,found,nd',valid',next⟩ := LayerCredit.next (a := a) (b := b) nd valid h ng
  apply hc c _ nd' valid' next
  rw [← equal]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩

theorem member {k : Nat} {l : List State} {s : State} (h : Closed k l) (p : s ∈ l) : Closed k [s] := by
  intro x hx
  exact (List.mem_singleton.mp hx) ▸ h s p

theorem nil (k : Nat) : Closed k [] := fun _ h => (List.not_mem_nil h).elim

end SparseLayers

namespace SparsePick

open LayerCredit SparseLayers

def pick (whole : List State) (ids : List Nat) : List State :=
  ids.filterMap fun i => whole[i]?

theorem picked {k : Nat} {whole : List State} (ids : List Nat) (h : Closed k whole) :
    Closed k (pick whole ids) := by
  intro s hs
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp hs
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact h s (eq ▸ List.getElem_mem hi)

theorem block {a b k : Nat} {ss whole : List State} (ids : List Nat)
    (goal : noGoal ss = true) (aligned : gen a b (k+1) ss = pick whole ids) (h : Closed (k+1) whole) :
    Closed (k+2) ss := transfer goal aligned (picked ids h)

def mk (a b : Nat) (masks : List Nat) (bank : List Nat) (code : Nat) :
    State := ⟨code.testBit 0,CreditWords.pool a b bank, masks.zipIdx.map
      (fun (mask,i) => (CreditWords.packed a b mask,(code >>> (1+4*i)) % 16))⟩

end SparsePick

namespace SparseCode

open SparsePick LayerCredit

def digits (w n : Nat) : List Nat :=
  (List.range (n.log2 / w)).map fun i => (n >>> (i*w)) % (1 <<< w)

def table (bits : Nat) (ws : List Nat) : Nat :=
  ws.foldr (fun w tail => w ||| (tail <<< bits)) 0

def state (a b : Nat) (masks : List Nat) (contents width rows code : Nat) : State :=
  let ds := (digits width rows).map fun i => (contents >>> (i*(a+b))) % (1 <<< (a+b))
  mk a b masks ds code

end SparseCode

namespace SparseIndex

open LayerCredit SparseLayers
open OneNotParam.Table124760 EmitCredit

def point (k : Nat) (s : State) : Prop :=
  s.bank.Nodup → Valid s.flag s.bank s.credits → ¬ live bopP uopP M60 k s.flag s.bank.toFinset

def range (k : Nat) (get : Nat → State) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → point k (get i)

def rows (get : Nat → State) (lo len : Nat) :=
  (List.range' lo len).map get

theorem used {k lo len get} (ok : Closed k (rows get lo len)) : range k get lo (lo+len) := by
  intro i hlo hhi
  apply ok
  apply List.mem_map.mpr
  exact ⟨i,List.mem_range'_1.mpr ⟨hlo,hhi⟩,rfl⟩

theorem base {a b k lo len get} (h : bare a b k (rows get lo len) = true) :
    range k get lo (lo+len) := used (terminal h)

theorem followed {k n : Nat} {get : Nat → State} (ok : range k get 0 n) (ids : List Nat)
    (small : ids.all (fun i => Nat.blt i n) = true) : Closed k (ids.map get) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ok i (Nat.zero_le _) (Nat.blt_eq.mp (List.all_eq_true.mp small i hi))

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (transfer goal eq (followed h indices small))

theorem join {k get lo mid hi} (l : range k get lo mid) (r : range k get mid hi) : range k get lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact l i hlo h
  · exact r i (by omega) hhi

def reprice (previous : List Credit) (changed : Nat) : List Credit :=
  previous.zipIdx.map fun (e,i) => (e.1,if changed.testBit i then e.2-1 else e.2)

def subbank (bank : List Nat) (take : Nat) : List Nat :=
  (bank.zipIdx.filter (fun p => take.testBit p.2)).map Prod.fst

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  match ws with
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t

def nextState (a b maskBits wordBits keepBits : Nat) (dict : Nat) (prior : Nat → State) (code : Nat) : State :=
  let flag := code.testBit 0
  let changed := (code >>> 1) % (1 <<< maskBits)
  let addr := (code >>> (1+maskBits)) % (1 <<< wordBits)
  let keep := (code >>> (1+maskBits+wordBits)) % (1 <<< keepBits)
  let old := prior (code >>> (1+maskBits+wordBits+keepBits))
  let word := (dict >>> (addr*(a+b))) % (1 <<< (a+b))
  ⟨flag,insertWord (CreditWords.packed a b word) (subbank old.bank keep),reprice old.credits changed⟩

def sequence : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,i =>
    if x % 2 = 0 then (x/2)::sequence xs i else
    let n := x/2+1
    List.range' i n ++ sequence xs (i+n)

end SparseIndex

namespace FastCredit

open OneNotParam.Table124760 OneNotParam.Projection124760
open ChainWide EmitCredit

def flat (n w : Nat) : Bool :=
  let v := Nat.land n w
  Nat.beq v 0 || Nat.beq v n

theorem flat_eq (n w : Nat) : flat n w = decide (Cst n w) := by
  unfold flat Cst
  rw [land_eq,Nat.and_comm n w]
  change ((w &&& n == 0) || (w &&& n == n)) = decide (w &&& n = 0 ∨ w &&& n = n)
  simp [Bool.beq_eq_decide_eq]

def within (n : Nat) : List Nat → Nat → Bool
  | [],_ => true
  | w::ws,left =>
    if flat n w then
      match left with
      | 0 => false
      | r+1 => within n ws r
    else within n ws left

theorem within_iff (n : Nat) (ws : List Nat) (left : Nat) :
    within n ws left = true ↔ ws.countP (flat n) ≤ left := by
  induction ws generalizing left with
  | nil => simp [within]
  | cons w ws ih =>
    cases left <;> cases h : flat n w <;> simp [within,h,ih]

theorem count_eq (n : Nat) {ws : List Nat} (nd : ws.Nodup) :
    ws.countP (flat n) = (ws.toFinset.filter (Cst n)).card := by
  have pred : flat n = (fun w => decide (Cst n w)) := funext (flat_eq n)
  rw [pred,List.filter_toFinset, List.toFinset_card_of_nodup (nd.filter _), List.countP_eq_length_filter]

def accepts (cap : Nat) (ws : List Nat) (cs : List Credit) : Bool :=
  cs.all fun e => Nat.ble e.2 cap && within e.1 ws (cap-e.2)

theorem accepted {cap : Nat} {u : Bool} {ws : List Nat} {cs : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 cap u ws.toFinset) (valid : Valid u ws cs) :
    accepts cap ws cs = true := by
  have prior := EmitCredit.accepted valid h
  apply List.all_eq_true.mpr
  intro e he
  have budget := of_decide_eq_true (List.all_eq_true.mp prior e he)
  simp only [Bool.and_eq_true,Nat.ble_eq]
  refine ⟨by omega,(within_iff _ _ _).mpr ?_⟩
  rw [count_eq _ nd]
  omega

abbrev Frame := Credit × List Nat

def frames (ws : List Nat) (cs : List Credit) : List Frame :=
  cs.map fun e => (e,ws.map fun w => w &&& e.1)

def shared (f : Frame) (w : Nat) : Bool :=
  let v := w &&& f.1.1
  Nat.beq v 0 || Nat.beq v f.1.1 || f.2.contains v

theorem shared_eq (p : List Nat) (e : Credit) (w : Nat) :
    shared (e,p.map fun x => x &&& e.1) w = free p e.1 w := by
  unfold shared free
  change ((w &&& e.1 == 0) || (w &&& e.1 == e.1) || (p.map (fun x => x &&& e.1)).contains (w &&& e.1)) = _
  simp only [List.contains_eq_any_beq,List.any_map,Function.comp_def,Bool.beq_eq_decide_eq]
  congr 1
  apply congrArg (fun f : Nat → Bool => p.any f)
  funext v
  by_cases h : w &&& e.1 = v &&& e.1
  · simp [h]
  · simp [h,Ne.symm h]

def single (z : Nat) (paid : Bool) (f : Frame) : Credit :=
  (f.1.1, if shared f z then f.1.2 else if paid then f.1.2-1 else 0)

theorem single_eq (p : List Nat) (e : Credit) (w : Nat) (paid : Bool) :
    single w paid (e,p.map fun x => x &&& e.1) = EmitCredit.price p [w] paid e := by
  simp only [single,EmitCredit.price,shared_eq,List.all_cons,List.all_nil,Bool.and_true]

def advance (parent child : Bool) (p c : List Nat) (cs : List Credit) (cache : List Frame) : List Credit :=
  if child && !parent then clear cs else
  let missing := fresh p c
  match missing with
  | [] => cs
  | [z] => if generated parent child p z then cache.map (single z true) else cache.map (single z false)
  | more => cs.map (EmitCredit.price p more false)

theorem advance_eq (parent child : Bool) (p c : List Nat) (cs : List Credit) :
    advance parent child p c cs (frames p cs) = EmitCredit.advance parent child p c cs := by
  unfold advance EmitCredit.advance
  cases hq : child && !parent
  · cases h : fresh p c with
    | nil => rfl
    | cons z rest =>
      cases rest with
      | nil => cases generated parent child p z <;> simp [frames,List.map_map,Function.comp_def,single_eq]
      | cons head tail => rfl
  · rfl

def scan (a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,cs => accepts 0 ws cs && nopt 0 u ws
  | 1,u,ws,cs => accepts 1 ws cs && nopt 1 u ws
  | k+2,u,ws,cs =>
    if !accepts (k+2) ws cs then false else
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      let cache := frames ws cs
      stepF u (k+1)
        (fun ls => scan a b (k+1) true ls (advance u true ws ls cs cache))
        (fun ls => scan a b (k+1) false ls (advance u false ws ls cs cache)) ws

theorem complete (a b k : Nat) {u : Bool} {ws : List Nat} {cs : List Credit}
    (nd : ws.Nodup) (run : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws cs) :
    scan a b k u ws cs = true := by
  induction k generalizing u ws cs with
  | zero => simpa [scan,accepted nd run valid] using nopt_complete 0 u ws nd run
  | succ k ih =>
    cases k with
    | zero => simpa [scan,accepted nd run valid] using nopt_complete 1 u ws nd run
    | succ k =>
      rw [scan,accepted nd run valid]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact nopt_complete _ _ _ nd run
      · rw [noKill run]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run'⟩ := step_kidsL nd run goal
          simp only [Bool.or_eq_true,List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          cases c with
          | mk flag bank =>
            cases flag <;> simp only [Bool.cond_false,Bool.cond_true,advance_eq] <;>
              exact ih nd' run' (EmitCredit.advanced valid)

end FastCredit

namespace SparseFast

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

def filterOne (a b k : Nat) (p : State) (cache : List FastCredit.Frame) (c : Bool × List Nat) : Option State :=
  if kill a b c.2 then none else
  let cs := FastCredit.advance p.flag c.1 p.bank c.2 p.credits cache
  if FastCredit.accepts k c.2 cs then some ⟨c.1,c.2,cs⟩ else none

def children (a b k : Nat) (p : State) : List State :=
  let cache := FastCredit.frames p.bank p.credits
  (kidsL p.flag k p.bank).filterMap (filterOne a b k p cache)

def gen (a b k : Nat) (ps : List State) := ps.flatMap (children a b k)

theorem descend {a b k : Nat} {s : State} (nd : s.bank.Nodup) (ok : Valid s.flag s.bank s.credits)
    (h : live bopP uopP M60 (k+2) s.flag s.bank.toFinset) (ng : s.bank ≠ [M60]) :
    ∃ c ∈ children a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨raw,hr,nd',tail⟩ := step_kidsL nd h ng
  let cs := EmitCredit.advance s.flag raw.1 s.bank raw.2 s.credits
  have ok' : Valid raw.1 raw.2 cs := advanced ok
  have pass := FastCredit.accepted nd' tail ok'
  refine ⟨⟨raw.1,raw.2,cs⟩,List.mem_filterMap.mpr ⟨raw,hr,?_⟩,nd',ok',tail⟩
  simp [filterOne,noKill tail,FastCredit.advance_eq,cs] at pass ⊢
  exact pass

theorem step {a b k : Nat} {ps known : List State} (ng : noGoal ps = true)
    (eq : gen a b (k+1) ps = known) (closed : Closed (k+1) known) : Closed (k+2) ps := by
  intro s hs nd ok h
  have ne : s.bank ≠ [M60] := by
    intro eq
    have caught := List.all_eq_true.mp ng s hs
    simp [eq] at caught
  obtain ⟨c,found,nd',valid',tail⟩ := descend (a := a) (b := b) nd ok h ne
  apply closed c _ nd' valid' tail
  rw [← eq]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (step goal eq (followed h indices small))

end SparseFast

namespace SM0b169f18b
open CreditWords CounterCore ChainWide
def bank := pool 5 3 [66,140,144,42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 3 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,3,6,bank,checked⟩
end SM0b169f18b

namespace SM3fe46e011
open CreditWords CounterCore ChainWide
def bank := pool 6 5 [392,530,1052,1056,322]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 5 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,5,8,bank,checked⟩
end SM3fe46e011

namespace SM864e94ee1
open CreditWords CounterCore ChainWide
def bank := pool 5 4 [66,136,268,272,34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,4,7,bank,checked⟩
end SM864e94ee1

namespace SMf5f5610d9
open CreditWords CounterCore ChainWide
def bank := pool 6 5 [132,774,1048,1568,336]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 5 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,5,8,bank,checked⟩
end SMf5f5610d9

namespace Sparse2042
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 8 8 [2752,3084,4208,37890,57472,16680]
def book : List Chart := [
  ⟨packed 8 8 29683,[0,56,32,40,48,8],[329,324,330,325,328],SM3fe46e011.m⟩,
  ⟨packed 8 8 8031,[0,16,24,32,48,8],[325,324,327,326,328],SMf5f5610d9.m⟩,
  ⟨packed 8 8 10127,[0,56,16,24,8],[325,329,324,326],SM864e94ee1.m⟩,
  ⟨packed 8 8 13011,[0,56,32,48,8],[325,329,328],SM0b169f18b.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 2042 :=
  original (m := 50175934510) (cap := 10) (ys := [5,29,1,19,2,20,32,33]) (ns := [23,35,25,31,26,3,21,27]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse2042

namespace FastIndexP2042
open SparseIndex LayerCredit
def d := SparseCode.table 16 [136,192,3788,4192,5120,5160,6896,7232,7292,7872,7932,19432,20460,20856,21800,23544,23932,38002,40062,40642,40654,40690,54570,54650,57322,57768,60392,61420,61944,62592,62890,62970,64504,65020,65514]
def v10 (_ : Nat) : State := ⟨true,Sparse2042.bank,CreditStart.entries Sparse2042.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 17 [125005,129239,113279,129663,129391,125189,129591,129447,113359,129743,31531,97067] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 22 [127191,129239,111231,113279,127615,129663,127343,129391,125271,129367,129695,129423,129591,129447,113359,129743,31531,97067,490111,520559,518477,514615,514471,506559,506351,490191,326443,457515,651631,653679,649477,654007] else (if i < 64 then SparseCode.table 22 [653735,637711,654095,555819,621355,1044847,1042693,1030711,1030863,1014543,850731,981803,1304837,1243559,1227471,1243855,1293087,1211179,1440095,1436215,1436071,1423519,1439903,1440351,1440271,1424079,1440463,1342251,1407787,1825191,1817295,1800943] else SparseCode.table 22 [1637163,1768235,1997611,2226975,2226935,2177835,2521899,2685791,2685847,2669535,2685919,3013471,3013527,2997215,3013599])) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 7 d v8
  (((if i < 96 then (if i < 32 then SparseCode.table 25 [125495,125351,121535,121327,113359,31531,97067,488063,326443,588119,588175,588471,588199,580367,588559,539435,572203,913775,911703,899855,817963,883499,1169975,1170127,1161999,1080107,1145643,1375019,1700183,1669543,1661647,1669839] else (if i < 64 then SparseCode.table 25 [1694495,1653547,2013903,1997611,2222647,2222503,2209951,2210511,2128683,2194219,2570399,2423595,2685739,3046187,3210027,3570475,3797791,3750699,4094763,4256607,4258655,4257823,4258687,4258711,4242399,4258783,4584287,4570079,4782891,5171623,5159631,5143339] else SparseCode.table 25 [5307179,5569323,5929771,6093611,6454059,6716203,6943583,6937495,6929439,6912991,7467269,7436711,7420715,7764779,7989671,7977215,7977743,7895851,7961387,8190763,8551211,8771703,8731435,9033847,9075499,9239391,9239447,9223263,9239647,9550943,9886415,9861931])) else (if i < 128 then SparseCode.table 25 [10201655,10025771,10287915,10648363,10868855,10910507,11123679,11107423,11725223,11713231,11696939,12794667,12958687,13318303,13171499,13490335,13490895,13482735,13400875,13466411,13752479,13712171,14014783,13982651,13990843,14014927,13925163,13990699,14343099,14367327,14220075,14482219] else (if i < 160 then SparseCode.table 25 [14792863,14842667,15067895,14997695,15005887,15063231,15022891,15325375,15366955,15530847,15526807,15531071,15514591,15530975,15854487,15842271,16153387,16415531,16677675,16890847,16874495,17415135,17684599,17775403,18037547,18152287,18152343,18709399,18693087,18709471,18725855,18725983] else SparseCode.table 25 [18937919,18987999,19201119,19201015,19839967,20102111]))) >>> (25*(i % 32))) % (1 <<< 25))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 40 := base (a := 8) (b := 8) (len := 40) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_40 : range 7 v7 40 51 := base (a := 8) (b := 8) (len := 11) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_51 : range 7 v7 51 70 := base (a := 8) (b := 8) (len := 19) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_70 : range 7 v7 70 110 := base (a := 8) (b := 8) (len := 40) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_110 : range 7 v7 110 131 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_131 : range 7 v7 131 139 := base (a := 8) (b := 8) (len := 8) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_139 : range 7 v7 139 166 := base (a := 8) (b := 8) (len := 27) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 166 := (join (join b7_0 (join b7_40 b7_51)) (join (join b7_70 b7_110) (join b7_131 b7_139)))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 6 := SparseFast.move 8 8 (len := 6) h7 (sequence [33,14,11,4,9] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_6 : range 8 v8 6 12 := SparseFast.move 8 8 (len := 6) h7 (sequence [3,6,3,26,48,3,34,1,38,1,36,56,11,18,5,20,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_12 : range 8 v8 12 18 := SparseFast.move 8 8 (len := 6) h7 (sequence [0,44,4,72,1,2,24,58,6,74,1,8,60,68,26,38,1,78,1,46,62,48,1,10,16,30,40,50,54,3,80,86,88,3,92,5,12,32,42,52,66,70,1,82,90,94,98,100,1] 46) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_18 : range 8 v8 18 24 := SparseFast.move 8 8 (len := 6) h7 (sequence [14,36,1,56,7,0,72,1,2,122,74,1,4,1] 60) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_24 : range 8 v8 24 30 := SparseFast.move 8 8 (len := 6) h7 (sequence [6,1,8,124,78,1,10,16,120,1,80,128,130,1,134,3,12,126,82,132,136,138,5,34,1] 68) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_30 : range 8 v8 30 36 := SparseFast.move 8 8 (len := 6) h7 (sequence [36,148,9,22,1,24,150,156,1,26,38,160,3,28,3,30,40,120,1,162,166,5] 78) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_36 : range 8 v8 36 42 := SparseFast.move 8 8 (len := 6) h7 (sequence [32,42,152,154,164,168,172,176,9,44,192,1,46,188,1,48,3] 93) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_42 : range 8 v8 42 48 := SparseFast.move 8 8 (len := 6) h7 (sequence [50,54,194,196,134,3,52,190,198,202,56,148,3,160,1,58,122,150,208,60,68,124,210,62,188] 102) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_48 : range 8 v8 48 54 := SparseFast.move 8 8 (len := 6) h7 (sequence [64,1,66,70,126,152,154,190,212,136,172,202,214,1,76,3,72,192,9,74,156,208,1,226,3,76,232,9] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_54 : range 8 v8 54 60 := SparseFast.move 8 8 (len := 6) h7 (sequence [222,5,250,5,78,210,160,9,224,226,3,80,220,162,194,1,228,1,244,252,254,5] 124) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_60 : range 8 v8 60 66 := SparseFast.move 8 8 (len := 6) h7 (sequence [82,164,212,230,234,1,246,258,268,272,3,224,1,226,1,92,130,196,134,228,3,230,288,290,292] 142) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_66 : range 8 v8 66 72 := SparseFast.move 8 8 (len := 6) h7 (sequence [94,132,168,136,234,288,292,1,96,3,260,1,98,138,172,302,1,268,304,1,100,198,202,272,290,292,102,104,140,178,274,1,144,5,182,206,1] 149) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_72 : range 8 v8 72 78 := SparseFast.move 8 8 (len := 6) h7 (sequence [110,142,180,310,1,144,276,1,296,112,146,312,316,182,1,280,322,1,114,204,314,206,282,294,296,116,306,1,186,284,308,1,118,216,328,186,286,298,330] 160) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_78 : range 8 v8 78 79 := SparseFast.move 8 8 (len := 1) h7 (sequence [] 166) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 79 := (join (join (join b8_0 (join b8_6 b8_12)) (join (join b8_18 b8_24) (join b8_30 b8_36))) (join (join b8_42 (join b8_48 b8_54)) (join (join b8_60 b8_66) (join b8_72 b8_78))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 6 := SparseFast.move 8 8 (len := 6) h8 (sequence [35,0,2,3,16,15,4,6,36,17,8,10,5,46,7,12,14,38,56,58,74,3,48,3,66,82,3,16,1,60,76,88,19] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_6 : range 9 v9 6 12 := SparseFast.move 8 8 (len := 6) h8 (sequence [24,42,78,46,102,9,26,44,64,90,48,104,122,126,1,28,50,92,66,1,114,3,30,80,94,82,116,124,126,1,32,52,70,84,1,118,128,5,34,54,72,86,98,1,120,130,132,1,138,140,3] 61) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 12 := (join b9_0 b9_6)
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [23] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 2042 := Sparse2042.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse2042.validity run)
end FastIndexP2042

namespace GateOrigin

open OneNotParam.Table124760 EmitCredit

def Origin (u : Bool) (ws : List Nat) (c : Bool × List Nat) : Prop :=
  ∃ w, generated u c.1 ws w = true ∧ ∀ x ∈ c.2, x = w ∨ x ∈ ws

theorem wasBinary {a b w : Nat} {ws : List Nat} (ha : a ∈ ws) (hb : b ∈ ws)
    (out : w = a &&& b ∨ w = a ||| b) (u v : Bool) : generated u v ws w = true := by
  simp only [generated,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
  exact Or.inr ⟨a,ha,b,hb,out⟩

theorem kept {d t f : Bool} {bank : List Nat} {q : Bool × List Nat}
    (h : q ∈ keepChk d t f bank) : q.2 = bank := by
  unfold keepChk at h
  repeat first | split at h | exact (List.not_mem_nil h).elim | exact congrArg Prod.snd (List.mem_singleton.mp h)

theorem bin {u d : Bool} {maxNext sz a b sa sb base w : Nat} {ws r : List Nat} {q}
    (ha : a ∈ ws) (hb : b ∈ ws) (hr : r ⊆ ws) (out : w = a &&& b ∨ w = a ||| b)
    (h : q ∈ kidsBOne d maxNext sz ws a b sa sb base r w) : Origin u ws q := by
  unfold kidsBOne at h
  have h' := mem_ite_nil h
  simp only [List.mem_append,or_assoc] at h'
  refine ⟨w,wasBinary ha hb out _ _,?_⟩
  rcases h' with h | h | h | h <;> rw [kept (mem_ite_nil h)] <;> intro x hx <;> simp only [mem_ins] at hx
  · exact hx.imp_right (fun hi => hr hi)
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ ha) (fun hi => hr hi)))
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ hb) (fun hi => hr hi)))
  · rcases hx with eq | eq | eq | old
    · exact Or.inl eq
    · exact Or.inr (eq ▸ ha)
    · exact Or.inr (eq ▸ hb)
    · exact Or.inr (hr old)

theorem middle {u d : Bool} {maxNext sz a sa pc mc : Nat} {ws pre rest mid : List Nat} {q}
    (ha : a ∈ ws) (p : pre ⊆ ws) (r : rest ⊆ ws) (m : mid ⊆ ws)
    (h : q ∈ innerKids d maxNext sz ws a sa pre pc rest mid mc) : Origin u ws q := by
  induction rest generalizing mid mc with
  | nil => simp [innerKids] at h
  | cons b tail ih =>
    have ⟨hb,ht⟩ := List.cons_subset.mp r
    have hr : rOf pre mid tail ⊆ ws := by simp [rOf,p,m,ht]
    simp only [innerKids,List.mem_append,or_assoc] at h
    rcases h with h | h | h
    · exact bin ha hb hr (Or.inl rfl) h
    · exact bin ha hb hr (Or.inr rfl) h
    · exact ih ht (List.cons_subset.mpr ⟨hb,m⟩) h

theorem outer {u d : Bool} {maxNext sz pc : Nat} {ws pre rest : List Nat} {q}
    (p : pre ⊆ ws) (r : rest ⊆ ws) (h : q ∈ outerKids d maxNext sz ws rest pre pc) :
    Origin u ws q := by
  induction rest generalizing pre pc with
  | nil => simp [outerKids] at h
  | cons a tail ih =>
    have ⟨ha,ht⟩ := List.cons_subset.mp r
    simp only [outerKids,List.mem_append] at h
    rcases h with h | h
    · exact middle ha p ht (by simp) h
    · exact ih (List.cons_subset.mpr ⟨ha,p⟩) ht h

theorem un {maxNext sz a base : Nat} {ws r : List Nat} {q}
    (ha : a ∈ ws) (hr : r ⊆ ws) (h : q ∈ kidsUOne maxNext sz ws a base r) : Origin true ws q := by
  unfold kidsUOne at h
  have h' := mem_ite_nil h
  rw [List.mem_append] at h'
  have gate : generated true false ws (nneg a) = true := by
    simp only [generated,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
    exact Or.inl ⟨⟨by decide,by decide⟩,a,ha,Nat.xor_comm _ _⟩
  rcases h' with h | h <;> obtain rfl := List.mem_singleton.mp (mem_ite_nil h) <;>
    refine ⟨nneg a,gate,?_⟩ <;> intro x hx <;> simp only [mem_ins] at hx
  · exact hx.imp_right (fun hi => hr hi)
  · exact hx.elim Or.inl (fun side => Or.inr (side.elim (fun eq => eq ▸ ha) (fun hi => hr hi)))

theorem unary {maxNext sz pc : Nat} {ws rest pre : List Nat} {q}
    (p : pre ⊆ ws) (r : rest ⊆ ws) (h : q ∈ uKids maxNext sz ws rest pre pc) :
    Origin true ws q := by
  induction rest generalizing pre pc with
  | nil => simp [uKids] at h
  | cons a tail ih =>
    have ⟨ha,ht⟩ := List.cons_subset.mp r
    simp only [uKids,List.mem_append] at h
    rcases h with h | h
    · exact un ha (by simp [p,ht]) h
    · exact ih (List.cons_subset.mpr ⟨ha,p⟩) ht h

theorem child {u : Bool} {k : Nat} {ws : List Nat} {c : Bool × List Nat} (h : c ∈ kidsL u k ws) :
    Origin u ws c := by
  unfold kidsL at h
  dsimp only at h
  split at h <;> rename_i hq
  · exact outer (by simp) (by simp) (mem_ite_nil h)
  · have hu : u = true := by cases u <;> simp_all
    rw [List.mem_append] at h
    exact h.elim (outer (by simp) (by simp)) (fun h => hu ▸ unary (by simp) (by simp) h)

theorem positive {u : Bool} {k : Nat} {p : List Nat} {c : Bool × List Nat} {w : Nat}
    (h : c ∈ kidsL u k p) (inChild : w ∈ fresh p c.2) : generated u c.1 p w = true := by
  obtain ⟨z,g,rest⟩ := child h
  obtain ⟨cw,pw⟩ := List.mem_filter.mp inChild
  rcases rest w cw with eq | mem
  · exact eq ▸ g
  · simp [mem] at pw

end GateOrigin

namespace GateCredit

open OneNotParam.Table124760 ChainWide
open EmitCredit
open FastCredit (Frame frames single)

theorem uniqueList {w : Nat} {xs : List Nat} (nd : xs.Nodup) (all : ∀ x ∈ xs, x=w) :
    xs=[] ∨ xs=[w] := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons z tail =>
    obtain rfl := all z (by simp)
    cases tail with
    | nil => exact Or.inr rfl
    | cons x xs =>
      obtain rfl := all x (by simp)
      simp at nd

def advance (u v : Bool) (p c : List Nat) (cs : List Credit) (fs : List Frame) : List Credit :=
  if v && !u then clear cs else
    match c.find? (fun w => !p.contains w) with
    | none => cs
    | some w => fs.map (single w true)

theorem advance_eq {u : Bool} {k : Nat} {p : List Nat} {c : Bool × List Nat}
    (mem : c ∈ kidsL u k p) (nd : c.2.Nodup) (cs : List Credit) :
    advance u c.1 p c.2 cs (frames p cs) = EmitCredit.advance u c.1 p c.2 cs := by
  obtain ⟨w,gate,all⟩ := GateOrigin.child mem
  have uniq : fresh p c.2 = [] ∨ fresh p c.2 = [w] := by
    refine uniqueList (nd.filter _) ?_
    intro x hx
    obtain ⟨xc,xp⟩ := List.mem_filter.mp hx
    rcases all x xc with hit | old
    · exact hit
    · simp [old] at xp
  have head : c.2.find? (fun w => !p.contains w) = (fresh p c.2).head? := List.head?_filter.symm
  rw [← FastCredit.advance_eq]
  unfold advance FastCredit.advance
  rw [head]
  cases c.1 && !u
  · rcases uniq with eq | eq
    · simp [eq]
    · simp [eq,gate]
  · rfl

def scan (a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,cs => FastCredit.accepts 0 ws cs && nopt 0 u ws
  | 1,u,ws,cs => FastCredit.accepts 1 ws cs && nopt 1 u ws
  | k+2,u,ws,cs =>
    if !FastCredit.accepts (k+2) ws cs then false else
    if k < 2 then nopt (k+2) u ws else if kill a b ws then false else
      let cache := frames ws cs
      stepF u (k+1)
        (fun ls => scan a b (k+1) true ls (advance u true ws ls cs cache))
        (fun ls => scan a b (k+1) false ls (advance u false ws ls cs cache)) ws

theorem complete (a b k : Nat) {u : Bool} {ws : List Nat} {cs : List Credit}
    (nd : ws.Nodup) (run : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws cs) :
    scan a b k u ws cs = true := by
  induction k generalizing u ws cs with
  | zero => simpa [scan,FastCredit.accepted nd run valid] using nopt_complete 0 u ws nd run
  | succ k ih =>
    cases k with
    | zero => simpa [scan,FastCredit.accepted nd run valid] using nopt_complete 1 u ws nd run
    | succ k =>
      rw [scan,FastCredit.accepted nd run valid]
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
      split
      · exact nopt_complete _ _ _ nd run
      · rw [noKill run]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run'⟩ := step_kidsL nd run goal
          simp only [Bool.or_eq_true,List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          have v : Valid c.1 c.2 (advance u c.1 ws c.2 cs (frames ws cs)) := by
            rw [advance_eq mem nd']
            exact EmitCredit.advanced valid
          cases c with
          | mk flag ls => cases flag <;> exact ih nd' run' v

end GateCredit

namespace GateFirst

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

def one (a b k : Nat) (p : State) (fs : List FastCredit.Frame) (c : Bool × List Nat) : Option State :=
  let cs := GateCredit.advance p.flag c.1 p.bank c.2 p.credits fs
  if FastCredit.accepts k c.2 cs then
    if kill a b c.2 then none else some ⟨c.1,c.2,cs⟩
  else none

def next (a b k : Nat) (p : State) : List State :=
  let fs := FastCredit.frames p.bank p.credits
  (kidsL p.flag k p.bank).filterMap (one a b k p fs)

def children (a b k : Nat) (ps : List State) := ps.flatMap (next a b k)

theorem descend {a b k : Nat} {s : State} (nd : s.bank.Nodup) (ok : Valid s.flag s.bank s.credits)
    (h : live bopP uopP M60 (k+2) s.flag s.bank.toFinset) (ng : s.bank ≠ [M60]) :
    ∃ c ∈ next a b (k+1) s, c.bank.Nodup ∧ Valid c.flag c.bank c.credits ∧
      live bopP uopP M60 (k+1) c.flag c.bank.toFinset := by
  obtain ⟨raw,hr,good,tail⟩ := step_kidsL nd h ng
  let cs := EmitCredit.advance s.flag raw.1 s.bank raw.2 s.credits
  have valid : Valid raw.1 raw.2 cs := advanced ok
  have pass := FastCredit.accepted good tail valid
  refine ⟨⟨raw.1,raw.2,cs⟩,List.mem_filterMap.mpr ⟨raw,hr,?_⟩,good,valid,tail⟩
  simp [one,GateCredit.advance_eq hr good,noKill tail]
  exact ⟨pass,rfl⟩

theorem step {a b k : Nat} {ps known : List State} (ng : noGoal ps = true)
    (eq : children a b (k+1) ps = known) (closed : Closed (k+1) known) : Closed (k+2) ps := by
  intro s hs nd ok run
  have ne : s.bank ≠ [M60] := by
    intro eq
    have caught := List.all_eq_true.mp ng s hs
    simp [eq] at caught
  obtain ⟨c,found,nd',valid',tail⟩ := descend (a := a) (b := b) nd ok run ne
  apply closed c _ nd' valid' tail
  rw [← eq]
  exact List.mem_flatMap.mpr ⟨s,hs,found⟩

theorem move (a b : Nat) {k n get next lo len} (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : children a b (k+1) (rows get lo len) = indices.map next) :
    range (k+2) get lo (lo+len) := used (step goal eq (followed h indices small))

end GateFirst

namespace SemanticStart

open OneNotParam.Table124760 OneNotParam.Projection124760
open CounterCore PaidOracle EmitCredit

structure Model where
  cap : Nat
  bank : List Nat
  excludes : ¬ build bopP uopP M60 cap true bank.toFinset

def ordinary (m : Machine) (nd : m.bank.Nodup) : Model :=
  ⟨m.cap,m.bank,fun h => ChainWide.noBuildFast m.positives m.negatives nd m.certified h⟩

structure View where
  mask : Nat
  yes : List Nat
  no : List Nat
  model : Model

def geometric (S : Finset Nat) (v : View) : Prop :=
  let n := v.mask
  let rows := rectRows v.yes v.no
  (n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n) ∧
  rows.length = 648 ∧ pack rows n = M2 ∧ pack rows (M60 &&& n) = M60 ∧
  ∀ x ∈ S, Available v.model.bank.toFinset (pack rows (x &&& n))

def quickGeometric (S : Finset Nat) (v : View) : Prop :=
  let n := v.mask
  (n &&& M2 = n ∧ M60 &&& n ≠ 0 ∧ M60 &&& n ≠ n) ∧
  648 = 648 ∧ FastRectangle.value v.yes v.no n = M2 ∧ FastRectangle.value v.yes v.no (M60 &&& n) = M60 ∧
  ∀ x ∈ S, Available v.model.bank.toFinset (FastRectangle.value v.yes v.no (x &&& n))

instance (S : Finset Nat) (v : View) : Decidable (geometric S v) := by
  letI : Decidable (quickGeometric S v) := by unfold quickGeometric; infer_instance
  apply decidable_of_iff (quickGeometric S v)
  simp only [quickGeometric,geometric,FastRectangle.rowLen,FastRectangle.packed]

def credits (vs : List View) : List Credit := vs.map fun v => (v.mask,v.model.cap+1)

theorem ready {vs : List View} {ws : List Nat} (ok : ∀ v ∈ vs, geometric ws.toFinset v) :
    Valid true ws (credits vs) := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨sane,len,mask,goal,inputs⟩ := ok v hv
  refine ⟨sane,?_⟩
  intro q hq t ht run
  apply v.model.excludes
  apply build_mono (k := q) _ (by omega)
  apply projectedBuild len mask goal run (by simpa [quota] using ht) v.model.bank.toFinset
  rintro x (⟨y,hy,rfl⟩ | hx)
  · exact inputs y hy
  · rcases hx with rfl | hx
    · exact Or.inl (pack_zero _)
    · have eq : x = v.mask := hx
      exact Or.inr (Or.inl (eq ▸ mask))

end SemanticStart

namespace Q3_3_278_2_2_5
open CreditWords CounterCore ChainWide
def bank := pool 4 5 [74,100,261,392]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 5 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨4,5,5,bank,checked⟩
end Q3_3_278_2_2_5

namespace Q3_4_2154_2_3_7
open CreditWords CounterCore ChainWide
def bank := pool 5 7 [274,396,1029,2120,3600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,7,bank,checked⟩
end Q3_4_2154_2_3_7

namespace Q4_4_33830_3_3_8
open CreditWords CounterCore ChainWide
def bank := pool 5 11 [900,4688,7176,18437,33034,57360]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 11 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,11,8,bank,checked⟩
end Q4_4_33830_3_3_8

namespace Q4_4_42574_3_3_8
open CreditWords CounterCore ChainWide
def bank := pool 8 8 [1105,3592,10372,12336,32810,49344]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,8,8,bank,checked⟩
end Q4_4_42574_3_3_8

namespace Q3_4_1070_2_3_7
open CreditWords CounterCore ChainWide
def bank := pool 5 7 [146,456,1033,2308,3600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,7,bank,checked⟩
end Q3_4_1070_2_3_7

namespace Sub898864
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 EmitCredit
def bank := pool 11 9 [98307,131100,214144,262368,303632,526080,528458]
def book : List Chart := [
  ⟨packed 11 9 518325,[18,45,0,36,63],[324,326,331,328,327,330,329],Q3_4_1070_2_3_7.m⟩,
  ⟨packed 11 9 572163,[0,72,9,81],[324,325,332,326,328],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 613635,[0,72,9,90],[324,325,332,327,329],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 679180,[18,72,27,90],[324,325,332,327,330],Q3_3_278_2_2_5.m⟩,
  ⟨packed 11 9 801632,[45,72,54,81],[324,325,332,326,331],Q3_3_278_2_2_5.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : Valid true bank (entries book) := by
  have v : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨hn,h0,h1,h⟩ := v e he
  exact ⟨⟨hn,h0,h1⟩,h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (closed : ¬ live bopP uopP M60 10 true bank.toFinset) :
    ¬ build bopP uopP M60 10 true bank.toFinset := noBuild (by decide +kernel) (by decide +kernel) closed
end Sub898864

namespace Solve898864
open PEqualNP.Outside.V_meta_124919__k14_aux EmitCredit OneNotParam.Table124760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : scan 11 9 10 true Sub898864.bank (CreditStart.entries Sub898864.book) = false := by decide +kernel
theorem excludes : ¬ build bopP uopP M60 10 true Sub898864.bank.toFinset := Sub898864.finish (by
  intro h
  have yes := complete 11 9 10 (by decide +kernel) h Sub898864.validity
  rw [check] at yes
  cases yes)
def model : SemanticStart.Model := ⟨10,Sub898864.bank,excludes⟩
end Solve898864

namespace HybridTools

open SparseIndex LayerCredit SemanticStart
open OneNotParam.Table124760 OneNotParam.Projection124760
open EmitCredit

def Good (k : Nat) (s : State) (v : View) : Prop :=
  geometric s.bank.toFinset v ∧ k ≤ v.model.cap + (s.bank.toFinset.filter (Cst v.mask)).card

instance (k : Nat) (s : State) (v : View) : Decidable (Good k s v) := by unfold Good; infer_instance

theorem excluded {k : Nat} {s : State} (v : View) (eq : Good k s v) : point k s := by
  intro _ _ run
  have all : Valid true s.bank (credits [v]) := ready (by simpa using eq.1)
  obtain ⟨sane,strong⟩ := all (v.mask,v.model.cap+1) (by simp [credits])
  exact LiveCredit.rejects sane.1 sane.2.1 sane.2.2 (by cases s.flag <;> decide) strong
    (by change k < v.model.cap + 1 + (s.bank.toFinset.filter (Cst v.mask)).card; have h := eq.2; omega) run

theorem paid (a b k : Nat) (s : State) (check : EmitCredit.scan a b k s.flag s.bank s.credits = false) :
    point k s := by
  intro nd ok run
  rw [EmitCredit.complete a b k nd run ok] at check
  cases check

theorem bare (a b k : Nat) (s : State) (check : FastStream.scan a b k s.flag s.bank = false) :
    point k s := by
  intro nd _ run
  rw [← FastStream.same,ChainWide.reducedComplete a b k _ _ nd run] at check
  cases check

theorem one {k i : Nat} {f : Nat → State} (v : point k (f i)) : range k f i (i+1) := by
  intro j hl hr
  have e : j=i := by omega
  exact e ▸ v

end HybridTools

namespace Fast3039Hybrid
open EmitCredit ChainWide OneNotParam.Table124760

def scan (lo a b : Nat) : Nat → Bool → List Nat → List Credit → Bool
  | 0,u,ws,_ => FastStream.scan a b 0 u ws
  | 1,u,ws,_ => FastStream.scan a b 1 u ws
  | k+2,u,ws,c =>
    if !accepts (k+2) ws c then false else
    if k+2 ≤ lo then FastStream.scan a b (k+2) u ws else
    if kill a b ws then false else
    stepF u (k+1) (fun v => scan lo a b (k+1) true v (advance u true ws v c))
        (fun v => scan lo a b (k+1) false v (advance u false ws v c)) ws

theorem complete (lo a b k : Nat) {u : Bool} {ws : List Nat} {credits : List Credit}
    (nd : ws.Nodup) (h : live bopP uopP M60 k u ws.toFinset) (valid : Valid u ws credits) :
    scan lo a b k u ws credits = true := by
  induction k generalizing u ws credits with
  | zero => exact nopt_complete 0 u ws nd h
  | succ k ih =>
    cases k with
    | zero => exact nopt_complete 1 u ws nd h
    | succ k =>
      rw [scan,accepted valid h]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [← FastStream.same]
        exact reducedComplete a b _ u ws nd h
      · rw [noKill h]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [stepF_eq]
        by_cases goal : ws = [M60]
        · simp [goal]
        · obtain ⟨c,mem,nd',run⟩ := step_kidsL nd h goal
          simp only [Bool.or_eq_true, List.any_eq_true]
          refine Or.inr ⟨c,mem,?_⟩
          obtain ⟨v,xs⟩ := c
          cases v <;> exact ih nd' run (advanced valid)

end Fast3039Hybrid


namespace Q34350Strong
open CreditStart CreditWords CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760
def bank := pool 7 9 [1800,5188,6192,16409,33314,57408]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c0 : Machine := ⟨5,5,7,pool 5 5 [193,262,336,536,644],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c1 : Machine := ⟨4,4,5,pool 4 4 [67,140,162,88],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c2 : Machine := ⟨4,6,7,pool 4 6 [65,161,328,386,512,524],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c3 : Machine := ⟨3,3,4,pool 3 3 [20,17,32,38],FastStream.checked (by decide +kernel)⟩
def book : List Chart := [⟨packed 7 9 50895,[9,18,54,0,27],[324,326,332,327,331],c0⟩,⟨packed 7 9 25933,[18,54,0,27],[325,330,327,331],c1⟩,⟨packed 7 9 30805,[18,54,0,36],[328,330,329,331],c1⟩,⟨packed 7 9 47206,[18,54,9,45],[328,330,329,332],c1⟩,⟨packed 7 9 24237,[45,18,0,27],[324,328,326,329,327,331],c2⟩,⟨packed 7 9 4774,[18,9,45],[324,329,326],c3⟩]
def credits := entries book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ready : EmitCredit.Valid true bank credits := by
  have h : PaidStep.valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨a,b,c,d⟩ := h e he
  exact ⟨⟨a,b,c⟩,d⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core (stop : ¬ live bopP uopP M60 9 true bank.toFinset) : ¬ build bopP uopP M60 9 true bank.toFinset :=
  noBuild (by decide +kernel) (by decide +kernel) stop
end Q34350Strong

namespace Q34350Tree
open OneNotParam.Table124760 LayerCredit
open EmitCredit ChainWide

def Good (k : Nat) (s : State) :=
  s.bank.Nodup → Valid s.flag s.bank s.credits → ¬ live bopP uopP M60 k s.flag s.bank.toFinset

structure Node (k : Nat) where
  s : State
  ok : Good k s

def cover (a b k : Nat) (s : State) (ns : List (Node (k+1)))
    (no : s.bank ≠ [M60])
    (ok : ∀ x ∈ children a b (k+1) s, x ∈ ns.map Node.s) : Node (k+2) :=
  ⟨s,by
    intro nd valid h
    obtain ⟨c,hc,cd,cv,run⟩ := next (a := a) (b := b) nd valid h no
    obtain ⟨x,_,eq⟩ := List.mem_map.mp (ok _ hc)
    exact (eq ▸ x.ok : Good (k+1) c) cd cv run⟩

def decode (a b : Nat) (ms : List Nat) (f : Bool) (w ds : List Nat) : State :=
  ⟨f,CreditWords.pool a b w,ms.zip ds⟩

end Q34350Tree

namespace Q34350LocalSplit
open Q34350Strong Q34350Tree LayerCredit
open EmitCredit OneNotParam.Table124760
open CreditWords SemanticStart
def cut (s : State) (v : View) (h : HybridTools.Good 8 s v) : Node 8 :=
  ⟨s,HybridTools.excluded v h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m0 : Model := ordinary (⟨4,4,6,pool 4 4 [74,100,136,141],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m1 : Model := ordinary (⟨4,7,7,pool 4 7 [261,578,1032,1124,1928],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m2 : Model := ordinary (⟨3,5,6,pool 3 5 [37,130,196,246],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m3 : Model := ordinary (⟨5,7,7,pool 5 7 [276,456,1309,2178,3600],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m4 : Model := ordinary (⟨7,9,8,pool 7 9 [780,4688,7200,23125,32810,57408],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m5 : Model := ordinary (⟨6,6,7,pool 6 6 [274,548,904,2605,3120],FastStream.checked (by decide +kernel)⟩ : CounterCore.Machine) (by decide +kernel)
def checked (s : State) (h : Fast3039Hybrid.scan 7 7 9 8 s.flag s.bank s.credits = false) : Node 8 :=
  ⟨s,by
    intro nd ok run
    have yes := Fast3039Hybrid.complete 7 7 9 8 nd run ok
    rw [h] at yes
    cases yes⟩
def masks := credits.map Prod.fst
def state := decode 7 9 masks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0 : Node 8 := cut (state true [1800,5964,6192,16409,33314,57408] [7,5,6,6,7,4]) (⟨packed 7 9 26061,[18,0,54,27],[324,330,331,327],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1 : Node 8 := checked (state true [1800,5188,5964,6192,16409,33314,57408] [7,5,6,6,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2 : Node 8 := checked (state true [1800,5188,7992,16409,33314,57408] [8,6,6,6,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3 : Node 8 := cut (state true [5188,6192,16409,18201,33314,57408] [7,5,6,6,7,5]) (⟨packed 7 9 59343,[18,9,54,27],[324,330,332,325,327,326,331],m1⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4 : Node 8 := checked (state true [1800,5188,6192,16409,34602,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5 : Node 8 := cut (state true [1800,5188,6192,16409,33314,59208] [7,5,6,6,7,5]) (⟨packed 7 9 26057,[0,54,27],[324,330,331,325,327],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6 : Node 8 := cut (state true [5188,6192,16409,33314,57408,59208] [7,5,6,6,7,5]) (⟨packed 7 9 26060,[18,27,54],[324,325,327,330,331],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,59208] [7,5,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8 : Node 8 := cut (state true [1800,5188,6192,21597,33314,57408] [7,5,5,6,7,5]) (⟨packed 7 9 59343,[0,9,18,27,54],[324,325,326,327,330,331,332],m3⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n9 : Node 8 := cut (state true [1800,6192,16409,21597,33314,57408] [7,5,5,6,7,5]) (⟨packed 7 9 59343,[18,9,0,54,27],[324,330,332,331,325,327,326],m3⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n10 : Node 8 := checked (state true [1800,5188,6192,16409,21597,33314,57408] [7,5,5,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11 : Node 8 := cut (state true [1800,5188,6192,16409,38502,57408] [7,6,6,5,7,4]) (⟨packed 7 9 65535,[9,0,45,36,18,27,54],[324,328,329,325,326,327,330,332,331],m4⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n12 : Node 8 := cut (state true [1800,6192,16409,33314,38502,57408] [7,6,6,5,7,4]) (⟨packed 7 9 63735,[18,0,9,54,36,45],[324,330,331,332,328,329],m5⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n13 : Node 8 := checked (state true [1800,5188,6192,16409,33314,38502,57408] [7,6,6,5,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n14 : Node 8 := cut (state true [1800,5188,6192,16409,33314,62532] [7,5,5,5,7,5]) (⟨packed 7 9 59343,[0,9,27,54],[324,325,326,330,331,332,327],m1⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n15 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,62532] [7,5,5,5,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n16 : Node 8 := checked (state true [1800,5188,16409,22585,33314,57408] [8,6,5,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n17 : Node 8 := checked (state true [1800,5188,16409,33314,39474,57408] [8,6,6,5,7,4]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n18 : Node 8 := cut (state true [1800,5188,16409,33314,57408,63600] [8,6,5,5,7,5]) (⟨packed 7 9 30932,[18,36,54],[324,328,329,330,331],m2⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n19 : Node 8 := checked (state true [1800,5188,6192,16409,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n20 : Node 8 := checked (state true [1800,5188,6192,33314,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n21 : Node 8 := checked (state true [1800,5188,6192,16409,33314,49723,57408] [7,6,6,6,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n22 : Node 8 := cut (state true [1800,5188,6192,33314,57408,57433] [7,5,5,6,8,5]) (⟨packed 7 9 26061,[0,18,27,54],[324,325,327,331],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n23 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,57433] [7,5,5,6,8,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n24 : Node 8 := cut (state true [1800,5188,6192,16409,57408,57954] [7,6,6,5,7,5]) (⟨packed 7 9 47334,[9,18,45,54],[324,328,329,332],m0⟩ : View) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n25 : Node 8 := checked (state true [1800,5188,6192,16409,33314,57408,57954] [7,6,6,5,7,5]) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def result : Node 9 := cover 7 9 7 (⟨true,bank,credits⟩) [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25]
  (by decide +kernel) (by decide +kernel)
theorem closed : ¬ build bopP uopP M60 9 true bank.toFinset := by
  apply core
  exact result.ok (by decide +kernel) ready
end Q34350LocalSplit

namespace Better3066
open CreditWords SemanticStart OneNotParam.Table124760
open OneNotParam.Projection124760

def bank := pool 14 16 [7864321,25165838,33554672,54797312,77664320,201328384,269517348,671219849,805320704]
def book : List View := [
  ⟨packed 14 16 260523482,[64,16,128,96,112,48,160],[324,326,333,336,327,337,328,335,334],(⟨9,Q34350Strong.bank,Q34350LocalSplit.closed⟩ : Model)⟩,
  ⟨packed 14 16 1015274254,[16,128,176,48,32,144,192],[324,327,337,339,325,338,326,333,336],(⟨9,Q34350Strong.bank,Q34350LocalSplit.closed⟩ : Model)⟩,
  ⟨packed 14 16 394657654,[16,32,64,80,96,128,144,160,176,192,208],[324,325,326,328,333,334,335,336,338],Solve898864.model⟩,
  ⟨packed 14 16 575563921,[64,176,112,0,208],[324,329,327,339,328,335,332],ordinary Q3_4_2154_2_3_7.m (by decide +kernel)⟩,
  ⟨packed 14 16 548100107,[16,176,48,0,192],[324,329,327,339,326,333,331],ordinary Q3_4_2154_2_3_7.m (by decide +kernel)⟩,
  ⟨packed 14 16 973533104,[128,64,176,112,144,80,160,208],[324,327,337,339,325,338,328,335],ordinary Q4_4_42574_3_3_8.m (by decide +kernel)⟩,
  ⟨packed 14 16 1010555649,[128,176,144,192,0],[324,329,325,338,330,326,336,331,327,337,339],ordinary Q4_4_33830_3_3_8.m (by decide +kernel)⟩,
  ⟨packed 14 16 554067978,[16,176,48,208],[324,327,339,328,334],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩]
def fund := credits book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank fund := ready (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (h : ¬ live bopP uopP M60 13 true bank.toFinset) : RootGlue.obligation 3066 :=
  CreditStart.original (m := 68719218687) (cap := 13) (ys := [33,2,20,32,0,18,24,30,1,19,7,5,29,11]) (ns := [4,22,28,34,10,3,21,27,9,26,8,6,25,31,23,35]) (xs := bank)
    (by decide +kernel) (CreditStart.noBuild (by decide +kernel) (by decide +kernel) h)
end Better3066

namespace GateFirstIndex3066
open SparseIndex LayerCredit
def d := SparseCode.table 30 [33030159,58467329,58720510,83431489,94441550,100208719,132461632,134034497,209192705,211883840,217651009,226494222,234428239,234883056,256124672,259794689,268252993,276333093,294683182,301498927,347181668,351900261,401978980,402503269,470845220,477660965,486119269,502896495,528262949,536721253,696385679,748884169,830486542,838350863,965903023,1006649088,1014513409,1018401517,1022967617,1040203760,1048068081,1061437184,1065107201,1073561409]
def v13 (_ : Nat) : State := ⟨true,Better3066.bank,Better3066.fund⟩
def v12 (i : Nat) : State := nextState 14 16 8 6 9 d v13
  ((SparseCode.table 24 [16711713,16450065,16189089,16713377,16715905,14623361,16614411,16681007,15701519,16684559,14656525,12565799,8372525,16620107,16485387,16489547,15700623,14657677,12566183,14659789,8373965] >>> (24*(i % 32))) % (1 <<< 24))
def v11 (i : Nat) : State := nextState 14 16 8 6 9 d v12
  (((if i < 32 then SparseCode.table 29 [16581643,15668751,12533031,8339757,14591629,25068555,25102383,24614415,25105935,24093709,23051559,20955437,25074251,25005739,25009867,24613519,24094861,23051943,24096973,20956877,41845771,41880111,41391631,41883151,40870925,39828775,37732653,41851467,41782811,41786443,41391247,41915535] else (if i < 64 then SparseCode.table 29 [40872589,40874189,37734093,66783279,66685963,65770127,64727181,64465549,83301903,83270219,83730011,74958541,80720589,81769165,92177419,92211247,91723279,92214799,90160423,88064301,92183115,92113931,92118091,91722383,90160807,88065741,116299279,115254285,113163559,108970285,133794827,132878991] else SparseCode.table 29 [148808717,142524717,167156299,165130445,158844621,180272423,199214285,218055345,232239309,225953485,251596465,249276557,247185063,249539789,265793741,259507917,280477351,297254567,316656333,352274609,352177755,352047963])) >>> (29*(i % 32))) % (1 <<< 29))
def v10 (i : Nat) : State := nextState 14 16 8 6 9 d v11
  (((if i < 64 then (if i < 32 then SparseCode.table 31 [7284365,24061581,40838797,40879309,91690511,91169805,90127655,88031533,108826283,108368527,124724237,121585965,142285387,141275341,138135245,157236519,175097037,208384205,205244109,225290381,225423053,238798541,242202829,257670823,274448039,292539085,327077467,327013883,343348751,342828045,341785895,339689773] else SparseCode.table 31 [360484379,360619083,360027279,360551567,360421519,359641293,376382477,373244205,393943627,393974927,393194125,392933581,389793485,408894759,426755277,460302989,460042445,456902349,476949133,477864143,478126287,477081293,477081805,473941709,494638223,493857421,493596877,490456781,511549531,510637261,534229197,533705933]) else (if i < 96 then SparseCode.table 31 [578735707,578671451,578800831,611166861,611298509,678146765,678408909,694923981,695186125,712754893,718779085,719304909,729730651,729666395,746436699,779556367,777993511,775897389,796691467,796234383,809451821,830151243,826001101,876332749,895336103,896511741,909887181,928759463,964611675,964547419,1013957837,1031750321] else SparseCode.table 31 [1048514225,1047506125,1098859185,1149192369,1149161051,1233078449,1256040589,1253949095,1255910605,1256172749,1256173261,1282387149,1282394829,1308569265,1333741745,1349503693,1405013595,1409207899,1409143643,1409144155,1426018481,1442796721])) >>> (31*(i % 32))) % (1 <<< 31))
def v9 (i : Nat) : State := nextState 14 16 8 6 9 d v10
  (((if i < 32 then SparseCode.table 31 [104318157,137866957,239029851,389532365,506971341,540909775,541040847,540520141,540520653,561681551,560705741,574529627,574076109,594260173,611037389,611301069,674736781,694924493,742346331,742378687,826264767,843030735,862695629,862960333,886812365,886550733,886029005,930863103,946582733,994036927,1013691597,1013955277] else SparseCode.table 31 [1080020159,1379380989,1446989403,1480044285,1617800397,1617931469,1617931981,1635724977,1667190363,1669287515,1686065329,1735240909,1735371981,1735372493,1735379661,1803497137]) >>> (31*(i % 32))) % (1 <<< 31))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 10 := base (a := 14) (b := 16) (len := 10) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_10 : range 9 v9 10 19 := base (a := 14) (b := 16) (len := 9) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b9_19 : range 9 v9 19 48 := base (a := 14) (b := 16) (len := 29) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 48 := (join b9_0 (join b9_10 b9_19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 4 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_4 : range 10 v10 4 8 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_8 : range 10 v10 8 12 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_12 : range 10 v10 12 16 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_16 : range 10 v10 16 20 := GateFirst.move 14 16 (len := 4) h9 (sequence [0] 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_20 : range 10 v10 20 24 := GateFirst.move 14 16 (len := 4) h9 (sequence [2,1] 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_24 : range 10 v10 24 28 := GateFirst.move 14 16 (len := 4) h9 (sequence [6,4] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_28 : range 10 v10 28 32 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_32 : range 10 v10 32 36 := GateFirst.move 14 16 (len := 4) h9 (sequence [9,10,5,18,10,1] 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_36 : range 10 v10 36 40 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,16,20,26,28] 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_40 : range 10 v10 40 44 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,32,34,28,34] 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_44 : range 10 v10 44 48 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,8,32] 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_48 : range 10 v10 48 52 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,10,3] 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_52 : range 10 v10 52 56 := GateFirst.move 14 16 (len := 4) h9 (sequence [12,42,5,14,48,52,16,44,50,52,1] 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_56 : range 10 v10 56 60 := GateFirst.move 14 16 (len := 4) h9 (sequence [18,1,56,20,44,56,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_60 : range 10 v10 60 64 := GateFirst.move 14 16 (len := 4) h9 (sequence [22,3,24,60,26,28,44,34,56] 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_64 : range 10 v10 64 68 := GateFirst.move 14 16 (len := 4) h9 (sequence [36,1,54,38,40,64,58,54] 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_68 : range 10 v10 68 72 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_72 : range 10 v10 72 76 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_76 : range 10 v10 76 80 := GateFirst.move 14 16 (len := 4) h9 (sequence [] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_80 : range 10 v10 80 84 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_84 : range 10 v10 84 88 := GateFirst.move 14 16 (len := 4) h9 (sequence [1] 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_88 : range 10 v10 88 92 := GateFirst.move 14 16 (len := 4) h9 (sequence [1,66,70] 35) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_92 : range 10 v10 92 96 := GateFirst.move 14 16 (len := 4) h9 (sequence [68,0,8] 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_96 : range 10 v10 96 100 := GateFirst.move 14 16 (len := 4) h9 (sequence [3,66,1,72,74,66,5] 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_100 : range 10 v10 100 104 := GateFirst.move 14 16 (len := 4) h9 (sequence [4,36,68,80,82,5,70,3] 42) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_104 : range 10 v10 104 108 := GateFirst.move 14 16 (len := 4) h9 (sequence [72,86,74,88,76,90,86,88,70,1] 47) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_108 : range 10 v10 108 112 := GateFirst.move 14 16 (len := 4) h9 (sequence [92,78,94,6] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_112 : range 10 v10 112 116 := GateFirst.move 14 16 (len := 4) h9 (sequence [80,82] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_116 : range 10 v10 116 118 := GateFirst.move 14 16 (len := 2) h9 (sequence [84] 48) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 118 := (join (join (join (join b10_0 (join b10_4 b10_8)) (join (join b10_12 b10_16) (join b10_20 b10_24))) (join (join (join b10_28 b10_32) (join b10_36 b10_40)) (join (join b10_44 b10_48) (join b10_52 b10_56)))) (join (join (join b10_60 (join b10_64 b10_68)) (join (join b10_72 b10_76) (join b10_80 b10_84))) (join (join (join b10_88 b10_92) (join b10_96 b10_100)) (join (join b10_104 b10_108) (join b10_112 b10_116)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_0 : range 11 v11 0 4 := GateFirst.move 14 16 (len := 4) h10 (sequence [7] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_4 : range 11 v11 4 8 := GateFirst.move 14 16 (len := 4) h10 (sequence [0,2,4,11,8,3] 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_8 : range 11 v11 8 12 := GateFirst.move 14 16 (len := 4) h10 (sequence [5,10,20,1,12,30,1,14,22] 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_12 : range 11 v11 12 16 := GateFirst.move 14 16 (len := 4) h10 (sequence [24,3,16,7,18,1] 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_16 : range 11 v11 16 20 := GateFirst.move 14 16 (len := 4) h10 (sequence [38,1,46,48,1,26,34,28,36,1,42,1] 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_20 : range 11 v11 20 24 := GateFirst.move 14 16 (len := 4) h10 (sequence [19,56,7,72,5] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_24 : range 11 v11 24 28 := GateFirst.move 14 16 (len := 4) h10 (sequence [58,76,1,60,90,1,62,78,80,5] 45) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_28 : range 11 v11 28 32 := GateFirst.move 14 16 (len := 4) h10 (sequence [64,11,66,1,102,5,68,3,70,82,72,112,102,3] 50) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_32 : range 11 v11 32 36 := GateFirst.move 14 16 (len := 4) h10 (sequence [84,94,100,114,126,74,86,96,108,116,124,126,88,98,1,110,118,3,16] 64) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_36 : range 11 v11 36 40 := GateFirst.move 14 16 (len := 4) h10 (sequence [3,38,134] 67) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_40 : range 11 v11 40 44 := GateFirst.move 14 16 (len := 4) h10 (sequence [15,42,146,1] 69) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_44 : range 11 v11 44 48 := GateFirst.move 14 16 (len := 4) h10 (sequence [138,142,1,140,144,148,1,0,7] 78) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_48 : range 11 v11 48 52 := GateFirst.move 14 16 (len := 4) h10 (sequence [158,2,3,138,1,160,4,162,168] 84) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_52 : range 11 v11 52 56 := GateFirst.move 14 16 (len := 4) h10 (sequence [170,142,1,164,134,5,166,1] 87) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_56 : range 11 v11 56 60 := GateFirst.move 14 16 (len := 4) h10 (sequence [176,182,172,174,1,180,1,8,56,158,10,58,0] 92) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_60 : range 11 v11 60 64 := GateFirst.move 14 16 (len := 4) h10 (sequence [12,60,160,1,14,62,162,1,16,1,164,1,18,166] 94) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_64 : range 11 v11 64 68 := GateFirst.move 14 16 (len := 4) h10 (sequence [20,76,2,22,78,168,1,24,80,170,26,86,138] 98) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_68 : range 11 v11 68 72 := GateFirst.move 14 16 (len := 4) h10 (sequence [28,88,172,3,30,90,4,6,32,92,188,190,196] 99) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_72 : range 11 v11 72 76 := GateFirst.move 14 16 (len := 4) h10 (sequence [34,96,142,36,98,174,1,192,7,178,1,38,204,134] 101) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_76 : range 11 v11 76 80 := GateFirst.move 14 16 (len := 4) h10 (sequence [206,176,3,136,208,210,178,1,194,214,116,118,42,180,1] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_80 : range 11 v11 80 84 := GateFirst.move 14 16 (len := 4) h10 (sequence [46,182,1,48,50,216,222,198,202,3,220,1,54,1] 111) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_84 : range 11 v11 84 86 := GateFirst.move 14 16 (len := 2) h10 (sequence [52,128,152,184,224,226,1,200,130,154,186,228,54,1] 116) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : range 11 v11 0 86 := (join (join (join (join b11_0 b11_4) (join b11_8 (join b11_12 b11_16))) (join (join b11_20 (join b11_24 b11_28)) (join b11_32 (join b11_36 b11_40)))) (join (join (join b11_44 b11_48) (join b11_52 (join b11_56 b11_60))) (join (join b11_64 (join b11_68 b11_72)) (join b11_76 (join b11_80 b11_84)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_0 : range 12 v12 0 4 := GateFirst.move 14 16 (len := 4) h11 (sequence [73,26,5] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_4 : range 12 v12 4 8 := GateFirst.move 14 16 (len := 4) h11 (sequence [3,28,15,8,11,78,1,88,1,0,10,40,92,7,12,70,94,3] 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_8 : range 12 v12 8 12 := GateFirst.move 14 16 (len := 4) h11 (sequence [2,14,44,96,116,3,16,46,80,98,5,18,48,8,118,128,1,4,20,50,100,120,138,1] 64) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_12 : range 12 v12 12 16 := GateFirst.move 14 16 (len := 4) h11 (sequence [6,22,52,102,1,122,130,24,54,82,104,132,3,72,26,1,106,124,5,58,28,108,3] 71) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_16 : range 12 v12 16 20 := GateFirst.move 14 16 (len := 4) h11 (sequence [30,74,110,126,1,32,76,78,150,1,34,112,152,160,162,1,36,66,88,134,144,156] 80) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_20 : range 12 v12 20 21 := GateFirst.move 14 16 (len := 1) h11 (sequence [38,68,86,114,1,136,146,1,158,1] 83) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : range 12 v12 0 21 := (join (join b12_0 (join b12_4 b12_8)) (join b12_12 (join b12_16 b12_20)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b13_0 : range 13 v13 0 1 := GateFirst.move 14 16 (len := 1) h12 (sequence [41] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : range 13 v13 0 1 := b13_0
theorem closed : RootGlue.obligation 3066 := Better3066.close (fun run => h13 0 (by decide) (by decide) (by decide +kernel) Better3066.validity run)
end GateFirstIndex3066

namespace PaidGuard

open OneNotParam.Projection124760 OneNotParam.Table124760
open RawBounds PaidStep

inductive Witness where
  | identical (p q : Nat)
  | monotone (p q : Nat)
  | alternating (p q r s : Nat)
  deriving Inhabited

def differs (m T p q : Nat) : Prop :=
  m.testBit p = true ∧ m.testBit q = true ∧ T.testBit p = true ∧ T.testBit q = false

instance (m T p q : Nat) : Decidable (differs m T p q) := by unfold differs; infer_instance

instance (p q w : Nat) : Decidable (inc p q w) := by unfold inc; infer_instance

def confirms (m T cap quota : Nat) (S : Finset Nat) : Witness → Prop
  | .identical p q => differs m T p q ∧ ∀ w ∈ S, w.testBit p = w.testBit q
  | .monotone p q => differs m T p q ∧ (quota = 0 ∨ cap < S.card) ∧ ∀ w ∈ S, inc p q w
  | .alternating p q r s => differs m T p q ∧ differs m T r s ∧
      ∀ w ∈ S, inc p q w ∧ inc q r w ∧ inc r s w

instance (m T cap quota : Nat) (S : Finset Nat) (f : Witness) : Decidable (confirms m T cap quota S f) := by
  cases f <;> unfold confirms <;> infer_instance

theorem invalid {m T k t cap quota : Nat} {S : Finset Nat} (f : Witness)
    (cf : confirms m T cap quota S f) (hk : k ≤ cap) (ht : t ≤ quota) (hu : quota ≤ 1)
    (live : Min Z0 m T k t S) : False := by
  cases f with
  | identical p q =>
    obtain ⟨⟨mp,mq,hp,hq⟩,all⟩ := cf
    have eq := live.1.sol.agrees p q (mp.trans mq.symm) all
    rw [hp,hq] at eq
    cases eq
  | monotone p q =>
    obtain ⟨⟨_,_,hp,hq⟩,limit,all⟩ := cf
    have hc := cardBound live
    have zero : t=0 := by omega
    have bad := monoSol live.1.sol zero all hp
    rw [hq] at bad
    cases bad
  | alternating p q r s =>
    obtain ⟨⟨mp,mq,hp,hq⟩,⟨mr,ms,hr,hs⟩,all⟩ := cf
    exact chainSol mp mq mr ms hp hq hr hs live.1.sol (ht.trans hu) all

def signature (p : Nat) (ws : List Nat) : Nat := enc (ws.map fun w => w.testBit p)

def ordered (x y : Nat) : Bool := Nat.beq (x &&& y) x

def findWitness (ys ns : List Nat) (ws : List Nat) (mono : Bool) : Option Witness := Id.run do
  let ps := ys.map fun i => (i,signature i ws)
  let qs := ns.map fun i => (i,signature i ws)
  let mut edges : List ((Nat × Nat) × (Nat × Nat)) := []
  for p in ps do
    for q in qs do
      if p.2 == q.2 then return some (.identical p.1 q.1)
      if ordered p.2 q.2 then
        if mono then return some (.monotone p.1 q.1)
        edges := (p,q) :: edges
  for e in edges do
    for f in edges do
      if ordered e.2.2 f.1.2 then return some (.alternating e.1.1 e.2.1 f.1.1 f.2.1)
  return none

def excluded (m T cap quota : Nat) (S : Finset Nat) (ys ns : List Nat) : Bool :=
  if cap+1 < S.card then true else
  match findWitness ys ns (S.sort (· ≤ ·)) (quota == 0 || cap < S.card) with
  | none => false
  | some f => decide (confirms m T cap quota S f)

end PaidGuard

namespace K3_3_401_2_2_6
open CounterCore ChainWide

def bank : List Nat := [word 2031616 676500,word 1984 811800,word 2095104 1082400,word 65472 2029501]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨4,5,6,bank,checked⟩
end K3_3_401_2_2_6

namespace K3_4_1070_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182638336 2164392968,word 532676608 7575375388,word 68186799873 17315143744,word 4161536 38959073424,word 68182605824 60603003104]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_1070_2_3_7

namespace K3_4_2154_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 68182638336 4328785936,word 536838144 6493178904,word 68715314945 17315143744,word 532676608 35712483972,word 68182605824 60603003104]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 7 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨5,7,7,bank,checked⟩
end K3_4_2154_2_3_7

namespace K3_4_2929_2_3_7
open CounterCore ChainWide

def bank : List Nat := [word 2097088 17734058512,word 66571993088 26601087768,word 68717379584 35468117024,word 2031616 39901631652,word 2080438272 66502719421]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨7,5,7,bank,checked⟩
end K3_4_2929_2_3_7

namespace K4_4_25640_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 72022426837319680 704031207014440,word 8384512 1971287379640432,word 35167200604160 4576202845593860,word 17171480576 15770299037123456,word 72057594037923841 46184447180147264,word 72057576858058752 54069596698708992]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 11 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨5,11,8,bank,checked⟩
end K4_4_25640_3_3_8

namespace K4_4_42567_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 143554428555886080 578721382704613384,word 8556380160 2025524839466146844,word 562941363486720 6944656592455360608,word 560759519969280 (65793 * 2^48 + 1103823438080),word (131070 * 2^48 + 0) (98689 * 2^48 + 142393223512448),word (130560 * 2^48 + 0) (109997 * 2^48 + 190961454788013)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨8,8,8,bank,checked⟩
end K4_4_42567_3_3_8

namespace K4_4_58920_3_3_8
open CounterCore ChainWide

def bank : List Nat := [word 70231573658624 72198606942111748,word 35958565445304320 721986069421117480,word 523264 2021560994379128944,word 36028797018962945 5775888555368939840,word 137438429184 6931066266442727808,word (65535 * 2^48 + 281337537757184) 9241421688590303744]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 9 8 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨7,9,8,bank,checked⟩
end K4_4_58920_3_3_8

namespace K5_4_960352_4_3_9
open CounterCore ChainWide
def bank : List Nat := [word (9007190673186823 * 2^48 + 279278100936705) (17609382707216 * 2^48 + 4402345676804),word (9007199254740991 * 2^48 + 281474974613505) (422625184973184 * 2^48 + 105656296243296),word 2251799811588096 (563500246630912 * 2^48 + 140875061657728),word (8998403170099200 * 2^48 + 0) (915687900775232 * 2^48 + 228921975193808),word (8787503087623 * 2^48 + 279275955550208) (2289219751938082 * 2^48 + 9354984563208),word (8388600 * 2^48 + 0) (3381001479785475 * 2^48 + 825439814400),word (9007199246352384 * 2^48 + 0) (4508001973047300 * 2^48 + 1100586419200)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 10 10 9 bank = true := StrictSearch.tested (by decide +kernel)
def machine : Machine := ⟨10,10,9,bank,checked⟩
end K5_4_960352_4_3_9

namespace Counters3071
open CounterCore RootGlue
open OneNotParam.Projection124760

def wide : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,2233928386592]
def stretch (x : Nat) : Nat :=
  if x = 1090785345 then 69810262081 else if x = 2181570690 then 139620524162 else if x = 4363141380 then 279241048324 else if x = 8726282760 then 558482096648 else if x = 34905131040 then 2233928386592 else x

def fallback : Chart := ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩
def charts : List Chart := [
  fallback,
  ⟨3779585641975,[2,20,36,0,18,5,11,1,19,7],[40,4,22,10,38,8,6,41,23,37],K5_4_960352_4_3_9.machine⟩,
  ⟨1605629902871,[37,24,30,32,0,2,1],[40,36,38,28,26,25,34,31,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨3643021462901,[38,11,29,24,5,0,2],[40,41,36,10,6,8,28,26,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3643021462848,[36,38,11,29,24],[40,41,10,6,8,28,26],K3_4_1580_2_3_7.machine⟩,
  ⟨1605629902848,[38,37,24,30,32],[40,36,28,26,25,34,31],K3_4_1580_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1855878858459,[39,7,24,1,0],[40,37,36,10,6,9,28,25,27,4,3],K4_4_25640_3_3_8.machine⟩,
  ⟨1855425873627,[36,39,7,1,0],[40,37,10,6,9,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1993351364637,[38,39,24,0,2],[40,36,28,26,27,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1855425873627,[36,39,7,1,0],[40,37,10,6,9,4,3],K3_4_1580_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3505548954816,[37,36,11,7,29,24],[40,41,10,6,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1954210119708,[40,33,32,2],[34,4,39,3,38],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨3435986944050,[40,5,1,19],[4,22,41,23,37],K3_3_401_2_2_6.machine⟩,
  ⟨1744830464025,[40,33,30,0],[34,4,39,3,36],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,36,11,5,0],[41,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨3573412793652,[40,2,5,11],[4,10,38,8,41],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨3435986944050,[40,5,1,19],[4,22,41,23,37],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,0,5,11],[4,10,36,6,41],K3_3_401_2_2_6.machine⟩,
  ⟨3367254363249,[40,36,11,5,0],[41,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨3559467515955,[41,30,18,19,0,1,5],[40,36,37,34,31,35,22,23,4],K4_4_58920_3_3_8.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨3768847958016,[37,41,32,20,19],[40,38,34,31,35,22,23],K3_4_1580_2_3_7.machine⟩,
  ⟨3643035353088,[38,41,18,20,24,29],[40,36,22,23,28,26],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨3505562320896,[37,41,18,19,24,29],[40,36,22,23,28,25],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416902848,[36,37,30,33,7],[40,39,34,31,10,6,9],K3_4_2154_2_3_7.machine⟩,
  ⟨3978213457977,[41,39,0,5,30,33],[40,36,4,3,34,35],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨2093796556830,[37,39,2,1,32,33],[40,38,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨3643035353088,[38,41,18,20,24,29],[40,36,22,23,28,26],K3_4_2668_2_3_7.machine⟩,
  ⟨3504706686144,[41,36,7,11,19,18],[40,37,10,6,22,23],K3_4_2668_2_3_7.machine⟩,
  ⟨1884416901147,[37,39,0,1,30,33],[40,36,4,3,34,31],K3_4_2668_2_3_7.machine⟩,
  ⟨1580933842368,[37,36,38,7,24],[40,10,6,8,28,25,26],K3_4_1070_2_3_7.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1954210119708,[40,33,32,2],[34,4,39,3,38],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,36,7,1,0],[37,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1744830464025,[40,33,30,0],[34,4,39,3,36],K3_3_401_2_2_6.machine⟩,
  ⟨1884416902875,[40,36,37,7,0,1,30,33],[39,10,6,9,4,3,34,31],K4_4_42567_3_3_8.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1511828489622,[40,2,1,7],[4,10,38,8,37],K3_3_401_2_2_6.machine⟩,
  ⟨1443461333013,[40,2,0,24],[4,28,38,26,36],K3_3_401_2_2_6.machine⟩,
  ⟨1535450808342,[40,37,32,2,1],[38,34,31,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305670059219,[40,0,1,7],[4,10,36,6,37],K3_3_401_2_2_6.machine⟩,
  ⟨1305670059219,[40,36,7,1,0],[37,10,6,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305988825107,[40,37,24,0,1],[36,28,25,4],K3_3_405_2_2_6.machine⟩,
  ⟨1305988826323,[40,36,0,24,37,1,7],[4,28,10,6,25],K3_4_2929_2_3_7.machine⟩]

def exceptions : List Nat := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fits (b : Fin 64) : b.val ∉ exceptions →
    Fits 4398046511103 (target36 + 68719476736*b.val) wide.toFinset (charts.getD b.val fallback) := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (other : ∀ b : Fin 64, b.val ∈ exceptions → Case 4398046511103 (target36 + 68719476736*b.val) wide.toFinset) : obligation 3071 := by
  apply extendCases 3071 64 4398046511103 wide.toFinset stretch
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
  intro b
  by_cases e : b.val ∈ exceptions
  · exact other b e
  · intro k hk t ht h
    exact chartRulesOut (fits b e) hk ht h

end Counters3071

namespace TriCore

open OneNotParam.Projection124760 OneNotParam.Table124760
open CounterCore ChainWide PaidGuard PaidStep

theorem boundedXor {m w : Nat} (h : w &&& m = w) : (w ^^^ m) &&& m = w ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun a : Nat => a.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_xor] at hi ⊢
  cases a : w.testBit i <;> cases b : m.testBit i <;> simp_all

theorem boundedOp {m x y : Nat} (hx : x &&& m = x) (hy : y &&& m = y) (d : Bool) :
    op d x y &&& m = op d x y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun a : Nat => a.testBit i) hx
  have h2 := congrArg (fun a : Nat => a.testBit i) hy
  simp only [Nat.testBit_and,op_bit] at h1 h2 ⊢
  cases d <;> cases a : x.testBit i <;> cases b : y.testBit i <;> cases c : m.testBit i <;> simp_all

theorem permuteLive {m T k t : Nat} {S : Finset Nat} (rows : List Nat)
    (cover : ∀ i, m.testBit i = true → i ∈ rows) (pm : pack rows m = m) (pt : pack rows T = T)
    (h : Live Z0 m T k t S) (bound : ∀ w ∈ S, w &&& m = w) :
    Live Z0 m T k t (S.image (pack rows)) := by
  induction h with
  | stop => simpa [pt] using (Live.stop : Live Z0 m T 0 0 {T})
  | @un k t a U tail ih =>
    have ha := bound a (Finset.mem_insert_self _ _)
    have hb : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hp
      · exact boundedXor ha
      · exact bound w (Finset.mem_insert_of_mem hp)
    simpa only [Finset.image_insert,pack_xor,pm] using (Live.un (a := pack rows a)
      (U := U.image (pack rows)) (by simpa only [Finset.image_insert,pack_xor,pm] using ih hb))
  | @bi k t d a b U ne _ tail ih =>
    have ha := bound a (Finset.mem_insert_self _ _)
    have hb := bound b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : pack rows a ≠ pack rows b := fun same => ne (pack_inj_mask rows m cover ha hb same)
    have hbnd : ∀ w ∈ insert (op d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hp
      · exact boundedOp ha hb d
      · exact bound w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
    simpa only [Finset.image_insert,pack_op] using (Live.bi (U := U.image (pack rows))
      fresh (al0 d (pack rows a) (pack rows b)) (by simpa only [Finset.image_insert,pack_op] using ih hbnd))

theorem permuteMin {m T k t : Nat} {S : Finset Nat} (rows undo : List Nat)
    (cover : ∀ i, m.testBit i = true → i ∈ rows) (pm : pack rows m = m) (pt : pack rows T = T)
    (qm : pack undo m = m) (qt : pack undo T = T)
    (facts : ∀ w ∈ S, w &&& m = w ∧ pack undo (pack rows w) = w)
    (h : Min Z0 m T k t S) : Min Z0 m T k t (S.image (pack rows)) := by
  refine ⟨permuteLive rows cover pm pt h.1 (fun w hw => (facts w hw).1),?_⟩
  intro q hq u hu sol
  have src := TwinRow.repack undo sol
  rw [qm,qt] at src
  apply h.2 q hq u hu
  apply src.mono le_rfl le_rfl
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with hw | hw
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    rw [(facts a ha).2]
    exact sub_C m S ha
  · rcases hw with rfl | hw
    · simp [pack_zero,C]
    · have eq : w = m := hw
      simp [eq,qm,C]

structure RawBlock where
  mask : Nat
  goal : Nat
  cap : Nat
  stock : List Nat
  lower : ∀ k ≤ cap, ∀ t ≤ 1, ¬ Sol Z0 mask goal k t (C mask (stock.toFinset : Set Nat))

def packedFits (m T : Nat) (stock yes no xs : List Nat) : Prop :=
  let rows := rectRows yes no
  rows.length=648 ∧ pack rows m=M2 ∧ pack rows T=M60 ∧ xs.Nodup ∧
  ∀ w ∈ stock, Available xs.toFinset (pack rows w)

def quickPackedFits (m T : Nat) (stock yes no xs : List Nat) : Prop :=
  648=648 ∧ FastRectangle.value yes no m=M2 ∧ FastRectangle.value yes no T=M60 ∧ xs.Nodup ∧
  ∀ w ∈ stock, Available xs.toFinset (FastRectangle.value yes no w)

instance (m T : Nat) (stock yes no xs : List Nat) : Decidable (packedFits m T stock yes no xs) := by
  letI : Decidable (quickPackedFits m T stock yes no xs) := by unfold quickPackedFits; infer_instance
  apply decidable_of_iff (quickPackedFits m T stock yes no xs)
  simp only [quickPackedFits,packedFits,FastRectangle.rowLen,FastRectangle.packed]

def block (m T cap : Nat) (stock yes no xs : List Nat) (hf : packedFits m T stock yes no xs)
    (hc : goodBank yes.length no.length cap xs = true) : RawBlock :=
  ⟨m,T,cap,stock,by
    intro k hk t ht sol
    obtain ⟨len,hm,hT,nd,hS⟩ := hf
    apply noBuildFast yes.length no.length nd hc
    apply build_mono (k := k) _ hk
    apply projectedBuild len hm hT sol ht xs.toFinset
    rintro x (hx | hx)
    · exact hS x (List.mem_toFinset.mp hx)
    · rcases hx with rfl | hx
      · exact Or.inl (pack_zero _)
      · have eq : x = m := hx
        exact Or.inr (Or.inl (eq ▸ hm))⟩

structure SmallChart where
  area : Nat
  rows : List Nat
  block : RawBlock

def fits (m T cap : Nat) (S : Finset Nat) (c : SmallChart) : Prop :=
  let n := c.area
  n &&& m = n ∧ T &&& n ≠ 0 ∧ T &&& n ≠ n ∧ cap ≤ c.block.cap+(S.filter (Cst n)).card ∧
  pack c.rows n = c.block.mask ∧ pack c.rows (T &&& n) = c.block.goal ∧
  ∀ w ∈ S, let a := pack c.rows (w &&& n)
    a = 0 ∨ a = c.block.mask ∨ a ∈ c.block.stock

instance (m T cap : Nat) (S : Finset Nat) (c : SmallChart) : Decidable (fits m T cap S c) := by
  unfold fits
  infer_instance

theorem excludes {m T cap k t : Nat} {S : Finset Nat} {c : SmallChart} (ok : fits m T cap S c)
    (hk : k ≤ cap) (ht : t ≤ 1) (h : Min Z0 m T k t S) : False := by
  obtain ⟨hn,h0,h1,hk',hm,hT,hS⟩ := ok
  obtain ⟨q,u,lq,lu,sol⟩ := h.const hn h0 h1
  have little := TwinRow.repack c.rows sol
  rw [hm,hT] at little
  apply c.block.lower q (by omega) u (by omega)
  apply little.mono le_rfl le_rfl
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with ⟨a,ha,rfl⟩ | hw
  · rcases hS a ha with hz | ho | hb
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ho)
    · exact Or.inl (List.mem_toFinset.mpr hb)
  · rcases hw with rfl | hw
    · exact Or.inr (Or.inl (pack_zero c.rows))
    · have eq : w = c.area := hw
      exact Or.inr (Or.inr (eq ▸ hm))

end TriCore

namespace TriNodes

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore PaidGuard PaidStep

def M : Nat := 1048575
def T : Nat := 969312
def yes : List Nat := [5,6,9,11,14,15,17,18,19]
def no : List Nat := [0,1,2,3,4,7,8,10,12,13,16]

def byPerm : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  [0,2,1,3,4,6,5,7,12,14,13,15,8,10,9,11,16,18,17,19],
  [0,1,3,2,8,9,11,10,4,5,7,6,12,13,15,14,16,17,19,18],
  [0,3,1,2,8,11,9,10,12,15,13,14,4,7,5,6,16,19,17,18],
  [0,2,3,1,12,14,15,13,4,6,7,5,8,10,11,9,16,18,19,17],
  [0,3,2,1,12,15,14,13,8,11,10,9,4,7,6,5,16,19,18,17]]

def rows (r : Fin 6) : List Nat := byPerm.getD r.val []
def undo (r : Fin 6) : List Nat := rows (if r=3 then 4 else if r=4 then 3 else r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem permFacts (r : Fin 6) :
    (∀ i : Fin 36, M.testBit i.val = true → i.val ∈ rows r) ∧
    pack (rows r) M = M ∧ pack (rows r) T = T ∧ pack (undo r) M = M ∧ pack (undo r) T = T := by
  fin_cases r <;> decide +kernel

structure Entry where
  cap : Nat
  quota : Nat
  wires : Finset Nat
  lower : ∀ k ≤ cap, ∀ t ≤ quota, ¬ Min Z0 M T k t wires

end TriNodes

namespace TriShort

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore PaidGuard PaidStep TriNodes
open ChainWide

def zeros (b : Nat) := List.range b
def ones (n b : Nat) := (List.range (n-b)).map (b+·)
def wireBank (n b : Nat) (ws : List Nat) := ws.map (FastRectangle.value (ones n b) (zeros b))

def rotated (r : Fin 6) (c : SmallChart) : SmallChart :=
  ⟨pack (undo r) c.area,c.rows.map (fun j => (rows r).getD j 0),c.block⟩

end TriShort

namespace TriSpeed

open OneNotParam.Projection124760 PaidStep
open TriNodes TriShort

theorem drops (S : Finset Nat) (a b : Nat) : dropTwo S a b = dropTwo S b a := by
  have e : (S.erase a).erase b = (S.erase b).erase a := by
    ext x
    simp only [Finset.mem_erase]
    tauto
  ext x
  simp [dropTwo,keeps,e]
  tauto

theorem swaps (m : Nat) (S : Finset Nat) (a b : Nat) (d : Bool) :
    biMoves m S a b d = biMoves m S b a d := by
  by_cases h : a = b
  · subst a
    rfl
  · simp only [biMoves,h,Ne.symm h,false_or,op_comm d a b,drops S a b]

def parts (m : Nat) (ws : List Nat) (P : Move → Prop) : Prop :=
  (∀ a ∈ ws, ∀ p ∈ unMoves m ws.toFinset a, P p) ∧
  ∀ a ∈ ws, ∀ b ∈ ws, a < b → ∀ d : Bool, ∀ p ∈ biMoves m ws.toFinset a b d, P p

instance (m : Nat) (ws : List Nat) (P : Move → Prop) [DecidablePred P] : Decidable (parts m ws P) := by
  unfold parts
  infer_instance

theorem covered {m : Nat} {ws : List Nat} {P : Move → Prop} (proof : parts m ws P) :
    ∀ p ∈ moves m ws.toFinset, P p := by
  rintro p hp
  rcases Finset.mem_union.mp hp with u | v
  · obtain ⟨a,ha,small⟩ := Finset.mem_biUnion.mp u
    exact proof.1 a (List.mem_toFinset.mp ha) p small
  · obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp v
    obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp v
    obtain ⟨d,_,small⟩ := Finset.mem_biUnion.mp v
    rcases lt_trichotomy a b with less | eq | more
    · exact proof.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) less d p small
    · subst a
      simp [biMoves] at small
    · rw [swaps] at small
      exact proof.2 b (List.mem_toFinset.mp hb) a (List.mem_toFinset.mp ha) more d p small

end TriSpeed

namespace TriShape

open OneNotParam.Projection124760 OneNotParam.Table124760
open TriCore TriShort ChainWide

structure Domain where
  n : Nat
  b : Nat
  facts : let rows := rectRows (ones n b) (zeros b)
    rows.length=648 ∧ pack rows (2^n-1)=M2 ∧ pack rows (2^n-2^b)=M60

def domain (n b : Nat) (facts :
    FastRectangle.value (ones n b) (zeros b) (2^n-1)=M2 ∧
    FastRectangle.value (ones n b) (zeros b) (2^n-2^b)=M60 := by decide +kernel) : Domain :=
  ⟨n,b,FastRectangle.rowLen _ _,by simpa only [FastRectangle.packed] using facts.1,
    by simpa only [FastRectangle.packed] using facts.2⟩

def matrix (d : Domain) (k : Nat) (ws : List Nat)
    (checked : StrictSearch.test (ones d.n d.b).length (zeros d.b).length k
      (wireBank d.n d.b ws).dedup = true := by decide +kernel) : RawBlock :=
  block _ _ k ws (ones d.n d.b) (zeros d.b) (wireBank d.n d.b ws).dedup (by
    obtain ⟨len,mask,goal⟩ := d.facts
    refine ⟨len,mask,goal,List.nodup_dedup _,?_⟩
    intro w hw
    rw [FastRectangle.packed]
    exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem hw)))) )
    (StrictSearch.tested checked)

def sample (c : RawBlock) (lo hi : Nat) : SmallChart :=
  let rs := (List.range (c.mask.log2+1)).map (fun i =>
    (if i < 12 then lo >>> (5*i) else hi >>> (5*(i-12))) % 32)
  ⟨rs.foldl (fun m i => m ||| (1 <<< i)) 0,rs,c⟩

end TriShape

namespace TriScalar3071
open TriCore TriNodes TriShort TriSpeed TriShape

def d0 := domain 16 10
def m0 := matrix d0 6 [5130,10336,12928,18444,33872,49920]
def d1 := domain 16 9
def m1 := matrix d1 6 [2570,5216,9228,16976,39040,57600]
def d2 := domain 12 8
def m2 := matrix d2 6 [770,1184,1348,2696,3312]
def d3 := domain 9 6
def m3 := matrix d3 3 [74,140,336,416]
def d4 := domain 8 5
def m4 := matrix d4 3 [98,144,164,216]
def d5 := domain 7 4
def m5 := matrix d5 3 [50,84,104]
def m6 := matrix d1 6 [2594,9732,12672,20528,35136,50184,63984]
def m7 := matrix d1 6 [2570,5216,9228,16976,39040,57600,63872]
def m8 := matrix d1 6 [3082,4688,8707,17504,17788,39040,57600]
def m9 := matrix d1 6 [3592,5380,8770,20576,41344,51216,61920]
def m10 := matrix d5 3 [18,35,84,104]
def d6 := domain 9 5
def m11 := matrix d6 4 [50,104,137,324,400]
def d7 := domain 6 4
def m12 := matrix d7 3 [24,34,44]
def m13 := matrix d0 6 [3106,6664,9348,37056,49200,58160,62400]
def d8 := domain 20 11
def m14 := matrix d8 7 [14432,37896,115072,147522,264452,598032,933472,1034112]
def m15 := matrix d1 6 [3592,5380,8770,36960,51216,59792,61920]
def m16 := matrix d0 6 [3082,10784,12480,20492,33936,49920,62400]
def d9 := domain 10 7
def m17 := matrix d9 5 [64,138,268,720,864]
def m18 := matrix d6 4 [84,104,266,400]
def d10 := domain 11 7
def m19 := matrix d10 5 [138,1088,1292,1744,1888]
def d11 := domain 8 4
def m20 := matrix d11 4 [20,136,198,232]
def m21 := matrix d2 5 [266,1216,1548,2448,3808]
def m22 := matrix d11 4 [18,72,156,232]
def m23 := matrix d2 5 [1412,2240,2520,2578,3808]
def d12 := domain 15 9
def m24 := matrix d12 6 [1538,8576,12836,19720,29120,31216]
def d13 := domain 10 6
def m25 := matrix d13 5 [226,560,836,952]
def d14 := domain 12 7
def m26 := matrix d14 5 [706,1552,2536,3332,3696]
def d15 := domain 11 8
def m27 := matrix d15 5 [266,524,716,1424,1760]
def d16 := domain 4 2
def m28 := matrix d16 3 [6,10]
def m29 := matrix d8 7 [14338,49248,173072,196992,329796,545032,837216,984960]
def m30 := matrix d0 6 [3592,6276,9250,20528,41152,54064,58304]
def m31 := matrix d14 5 [194,900,1288,2576,3432,3696]
def m32 := matrix d10 5 [386,1088,1172,1624,1888]
def d17 := domain 14 8
def m33 := matrix d17 6 [1668,2338,10432,13064,15600]
def m34 := matrix d14 5 [396,522,1168,2336,3792,3936]
def m35 := matrix d5 2 [50,84,104]
def m36 := matrix d5 3 [50,77,84,104]
def d18 := domain 17 9
def m37 := matrix d18 6 [2570,21516,41552,80000,116064,129408]
def d19 := domain 18 9
def m38 := matrix d19 6 [41506,68740,153096,235824,254400]
def m39 := matrix d6 3 [98,336,420,472]
def d20 := domain 18 10
def m40 := matrix d20 6 [5130,43020,83024,135424,160128,232032,258944]
def m41 := matrix d5 3 [49,84,104,110]
def m42 := matrix d4 3 [21,98,164,216]
def m43 := matrix d17 4 [1796,4418,10760,13456,14560]
def m44 := matrix d11 3 [37,82,148,232]
def d21 := domain 6 3
def m45 := matrix d21 2 [25,42,52]
def m46 := matrix d4 3 [98,180,200,216]
def m47 := matrix d10 4 [450,1256,1676,1904]
def d22 := domain 13 7
def m48 := matrix d22 5 [898,3204,5416,6736,7264]
def m49 := matrix d8 6 [10250,167948,329808,550016,643424,943744,1017600]
def m50 := matrix d8 6 [6154,123840,172044,329872,545312,943296,1017600]
def m51 := matrix d4 3 [98,149,164,216]
def m52 := matrix d9 3 [204,266,656,864]
def d23 := domain 14 7
def m53 := matrix d23 5 [1668,2434,10832,13080,15456]
def d24 := domain 11 5
def m54 := matrix d24 5 [354,676,1224,1808,2008]
def m55 := matrix d24 5 [354,676,1224,1808]
def m56 := matrix d4 3 [100,177,200,222]
def m57 := matrix d22 4 [1186,2436,4872,7232,7792]
def m58 := matrix d17 5 [1412,2578,8472,13856,14808,16096]
def d25 := domain 13 6
def m59 := matrix d25 5 [1346,2832,4804,7336,7984]
def m60 := matrix d12 5 [1546,5152,10252,17040,29984,31168]
def d26 := domain 19 10
def m61 := matrix d26 6 [3088,83010,137476,306200,471648,508800]
def m62 := matrix d11 3 [52,168,209,238]
def m63 := matrix d26 6 [3082,86028,140560,309344,471616,508800]
def m64 := matrix d23 5 [392,2690,5664,9612,14672,15968]
def m65 := matrix d12 5 [1570,6660,17672,25912,28848,31168]
def d27 := domain 19 11
def m66 := matrix d27 6 [14376,21508,67842,311680,434288,468544,509824]
def m67 := matrix d20 6 [5130,37120,75788,148560,232032,258944]
def m68 := matrix d17 5 [2370,5636,8984,14480,15584]
def m69 := matrix d10 3 [546,1412,1736,1904]
def m70 := matrix d12 4 [1538,12836,19592,26928,29120]
def m71 := matrix d14 3 [1298,2692,3288,3936]
def m72 := matrix d8 6 [6192,105264,172066,329860,545288,943296,1017600]
def m73 := matrix d8 6 [6154,172044,329872,545312,943296,1017600,1042368]
def m74 := matrix d8 6 [45074,84036,99584,682136,815328,919040,1017600]
def m75 := matrix d8 6 [14348,49162,410240,623872,862800,930912,1034112]
def m76 := matrix d8 6 [14356,18690,426368,607744,893016,930912,1034112]
def m77 := matrix d8 6 [24768,172066,329860,545288,924720,1017600,1042368]
def m78 := matrix d8 6 [10250,167948,329808,549504,939104,1017600,1042304]
def m79 := matrix d11 3 [68,177,216,238]
def m80 := matrix d11 3 [154,212,232]
def m81 := matrix d26 6 [83010,137476,303120,306200,471648,508800]
def m82 := matrix d12 5 [3332,6240,8770,22040,26512,31200]
def m83 := matrix d3 4 [226,372,392,440]
def d28 := domain 12 6
def m84 := matrix d28 5 [450,1604,2832,3240,3888]
def d29 := domain 10 5
def m85 := matrix d29 4 [164,328,610,948,984]
def m86 := matrix d9 4 [356,390,712,880]
def d30 := domain 16 8
def m87 := matrix d30 5 [1824,6402,27204,46216,50992,63680]
def m88 := matrix d22 4 [450,5904,6796,7400,8048]
def m89 := matrix d28 4 [706,1424,2380,3688,4016]
def d31 := domain 15 7
def m90 := matrix d31 5 [1666,8592,14880,19780,29080,32352]
def m91 := matrix d13 3 [226,656,836,952]
def m92 := matrix d31 5 [914,7456,20616,26176,30876,32608]
def m93 := matrix d23 5 [3616,4754,9604,14680,15968]
def m94 := matrix d31 5 [3202,13604,23112,25488,31840]
def m95 := matrix d25 4 [706,5520,6476,7784,8112]

def atlas : Array SmallChart := [sample m0 546422177714637952 306630,
sample m1 192757627856587904 576105,
sample m1 412413734881134848 640591,
sample m2 546561087327572032 0,
sample m2 546458633140012288 0,
sample m3 19320374888704 0,
sample m3 20451025980544 0,
sample m3 12619797147680 0,
sample m4 525441469696 0,
sample m4 183916135680 0,
sample m4 383631106080 0,
sample m5 12118658080 0,
sample m4 522311577664 0,
sample m3 5813276319808 0,
sample m4 486618990720 0,
sample m4 227167799808 0,
sample m3 21521547725056 0,
sample m6 526334294656290176 607593,
sample m7 233254877844966528 607854,
sample m3 20390896633216 0,
sample m7 412413734881134848 640591,
sample m4 600860672096 0,
sample m5 20987776032 0,
sample m8 222347722139762915 607854,
sample m9 701837008888246528 575790,
sample m10 5579605314 0,
sample m11 5713757013090 0,
sample m10 18867553602 0,
sample m12 213190883 0,
sample m13 232185418043502656 306661,
sample m14 512404349562007808 669328254534,
sample m15 655774140661305728 576997,
sample m16 553275696764653664 300486,
sample m16 330242959461494816 211311,
sample m17 680811477409856 0,
sample m18 7228004475024 0,
sample m19 6317214533059968 0,
sample m20 190705808419 0,
sample m21 659265325717947776 0,
sample m12 183928035 0,
sample m22 600864883939 0,
sample m23 202150955688791072 0,
sample m12 183734700 0,
sample m21 691948201480358144 0,
sample m24 553141365257635072 19633,
sample m25 195282738873440 0,
sample m26 511354869257865248 0,
sample m27 19643235329968384 0,
sample m28 604482 0,
sample m3 19350439562368 0,
sample m3 15915406298240 0,
sample m4 499906546176 0,
sample m4 599753375808 0,
sample m16 556445594921895296 202089,
sample m5 19912984608 0,
sample m11 5813721960840 0,
sample m10 5677027656 0,
sample m11 20018148655364 0,
sample m12 317006252 0,
sample m29 699617332260048384 497456159282,
sample m13 337114908273446144 211429,
sample m16 406701014684862720 170478,
sample m4 225020250624 0,
sample m4 591163179072 0,
sample m5 19904596000 0,
sample m3 16985928042752 0,
sample m4 393501281664 0,
sample m10 18441355492 0,
sample m12 183927939 0,
sample m30 222052223423744032 376110,
sample m3 7083546554400 0,
sample m12 183734316 0,
sample m4 325714321504 0,
sample m31 556883446739320864 0,
sample m3 10279200197760 0,
sample m4 222738614656 0,
sample m5 16582577216 0,
sample m4 329143879168 0,
sample m4 315856323712 0,
sample m32 6169673390753024 0,
sample m4 187033849920 0,
sample m4 493353185376 0,
sample m5 15239021696 0,
sample m32 6172865920602176 0,
sample m12 213094728 0,
sample m12 479529377 0,
sample m5 16587820096 0,
sample m5 16484762880 0,
sample m33 228880183978926208 463,
sample m33 229101084990278720 169,
sample m4 191328948288 0,
sample m4 624062138496 0,
sample m5 19533988992 0,
sample m34 668333933944082528 0,
sample m35 9870312576 0,
sample m35 16587820096 0,
sample m36 16587820096 0,
sample m35 16484762880 0,
sample m35 16582577216 0,
sample m35 15239021696 0,
sample m5 9870312576 0,
sample m37 233254877844966528 15256875,
sample m12 375622978 0,
sample m38 511352424389249056 656977199,
sample m39 16017209690240 0,
sample m40 403636639439752320 321501669,
sample m35 20987776032 0,
sample m36 19912984608 0,
sample m36 20987776032 0,
sample m41 19912984577 0,
sample m42 525430295808 0,
sample m43 235967709917036640 463,
sample m35 19907741728 0,
sample m44 486713731208 0,
sample m45 475213892 0,
sample m46 487659209856 0,
sample m4 397930466816 0,
sample m47 16414932707051552 0,
sample m48 413857938036264448 9,
sample m49 231249330921770112 599670760619,
sample m50 198519483048103040 637376248294,
sample m51 325714321504 0,
sample m35 19912984608 0,
sample m52 403834409485696 0,
sample m10 15542388963 0,
sample m45 622280780 0,
sample m46 527521907968 0,
sample m46 314816104576 0,
sample m53 417198254025228384 302,
sample m5 16484762688 0,
sample m5 19907741728 0,
sample m5 21017136192 0,
sample m54 10779113348448352 0,
sample m54 17569690686636096 0,
sample m54 20953781231488032 0,
sample m55 22044503007397920 0,
sample m35 15206844544 0,
sample m35 19912984960 0,
sample m56 527521914881 0,
sample m56 314816106498 0,
sample m57 233679690946578816 19,
sample m36 18872796224 0,
sample m44 187340725315 0,
sample m58 402269766944887040 463,
sample m59 559980672915474944 9,
sample m56 211831358472 0,
sample m60 517122768439150848 17999,
sample m61 222376515961194528 21023270382,
sample m62 634088076680 0,
sample m63 222379946227764352 19918175531,
sample m35 12118658080 0,
sample m35 19904596000 0,
sample m4 630926360672 0,
sample m64 666085829990461952 459,
sample m48 668062820549935200 9,
sample m10 15253717220 0,
sample m60 547381328401894528 18030,
sample m10 15542520035 0,
sample m65 510258620562180224 17906,
sample m66 332257107099291904 19842669093,
sample m12 508792225 0,
sample m67 403636639439752320 624212453,
sample m68 629775535742127136 467,
sample m69 20879949598689312 0,
sample m70 413715684363700608 20038,
sample m71 667875746912798752 0,
sample m72 198519483218855008 637376248294,
sample m73 198519483048103040 637376248294,
sample m56 321553435660 0,
sample m35 21011893312 0,
sample m4 628711768096 0,
sample m46 178712096832 0,
sample m56 487659212801 0,
sample m45 622280769 0,
sample m4 215992242208 0,
sample m74 512394969551865888 665155979817,
sample m70 511352424389215360 18985,
sample m71 704084898332675104 0,
sample m71 705356895977999424 0,
sample m75 552150602034154624 637045773931,
sample m76 230852482528708736 605029766734,
sample m77 558807238869847072 639458646190,
sample m78 198519106500267136 637376248015,
sample m79 672547744003 0,
sample m80 603922540578 0,
sample m81 556765348961324096 18910189867,
sample m82 222126751463379200 15726,
sample m42 325725495392 0,
sample m43 619893777699965312 623,
sample m45 476219428 0,
sample m46 321553444960 0,
sample m57 629609599514787936 14,
sample m83 15721102917664 0,
sample m84 337191168570887680 0,
sample m46 211831365664 0,
sample m85 615129042487808 0,
sample m84 344045420745736288 0,
sample m36 6917525536 0,
sample m51 525441469696 0,
sample m52 509281520816224 0,
sample m86 613851104053504 0,
sample m56 178712086540 0,
sample m12 213190787 0,
sample m36 15547631712 0,
sample m35 21017136192 0,
sample m36 15542388832 0,
sample m39 10395500022272 0,
sample m35 20977290272 0,
sample m5 21011893312 0,
sample m59 343630904862051840 5,
sample m87 654483302195012096 506067,
sample m45 515148834 0,
sample m88 553316211956428928 9,
sample m89 337294554676900352 0,
sample m90 237117965476438528 14511,
sample m35 9870312544 0,
sample m91 649306092996640 0,
sample m35 16484762688 0,
sample m92 511344962589700128 19954,
sample m5 9870312544 0,
sample m93 511491898789465120 625,
sample m54 10773605052891232 0,
sample m54 20953609097251872 0,
sample m39 10382212466816 0,
sample m39 6022988434688 0,
sample m39 6990564953472 0,
sample m39 6994994138624 0,
sample m94 668062820544557568 6313,
sample m39 5997453511168 0,
sample m45 308447267 0,
sample m95 187583917600059904 9].toArray
end TriScalar3071

namespace TriZipped

open OneNotParam.Projection124760 OneNotParam.Table124760
open PaidStep PaidGuard TriNodes TriCore
open TriShape TriScalar3071

abbrev Stamp := Bool × Nat × List Nat

def eraseWire (ws : List Nat) (w : Nat) := ws.filter (fun a => a != w)

theorem erase_eq (ws : List Nat) (w : Nat) : (eraseWire ws w).toFinset = ws.toFinset.erase w := by
  ext a
  simp [eraseWire,and_comm]

def asMove (s : Stamp) : Move := (s.1,s.2.1,s.2.2.toFinset)

def unary (ws : List Nat) (a : Nat) : List Stamp :=
  let z := a ^^^ M
  if z = 0 ∨ z = M ∨ z ∈ ws then [] else
    [(true,z,z::ws),(true,z,z::eraseWire ws a)]

def binary (ws : List Nat) (a b : Nat) (d : Bool) : List Stamp :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = M ∨ z ∈ ws then [] else
    [(false,z,z::ws),(false,z,z::eraseWire ws a),(false,z,z::eraseWire ws b),
      (false,z,z::eraseWire (eraseWire ws a) b)]

theorem unary_eq (ws : List Nat) (a : Nat) :
    ((unary ws a).map asMove).toFinset = unMoves M ws.toFinset a := by
  unfold unary unMoves
  dsimp only
  simp only [List.mem_toFinset]
  split
  · rfl
  · simp [asMove,keeps,erase_eq]

theorem binary_eq (ws : List Nat) (a b : Nat) (d : Bool) :
    ((binary ws a b d).map asMove).toFinset = biMoves M ws.toFinset a b d := by
  unfold binary biMoves
  dsimp only
  simp only [List.mem_toFinset]
  split
  · rfl
  · ext x
    simp [asMove,dropTwo,keeps,erase_eq]
    tauto

def choices (ws : List Nat) : List Stamp :=
  ws.flatMap (unary ws) ++ ws.flatMap (fun a => ws.flatMap (fun b =>
    if a < b then binary ws a b false ++ binary ws a b true else []))

theorem reachable {ws : List Nat} {p : Move} (hp : p ∈ moves M ws.toFinset) :
    ∃ s ∈ choices ws, asMove s = p := by
  apply TriSpeed.covered (P := fun p => ∃ s ∈ choices ws, asMove s = p) ?_ p hp
  constructor
  · intro a ha p h
    rw [← unary_eq] at h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ⟨s,List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ha,hs⟩),eq⟩
  · intro a ha b hb less d p h
    rw [← binary_eq] at h
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    refine ⟨s,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩),eq⟩
    simp only [less,↓reduceIte]
    cases d with
    | false => exact List.mem_append_left _ hs
    | true => exact List.mem_append_right _ hs

def enabled (k u : Nat) (s : Stamp) : Bool :=
  (!s.1 || u == 1) && Nat.ble s.2.2.toFinset.card (k+1)

def tags (data : List Nat) : List Nat := data.flatMap fun word =>
  (List.range 6).map fun i => (word >>> (11*i)) % 2048

def pair (j : Nat) : Witness :=
  let idx := j % 99
  let p := yes.getD (idx/11) 0
  let q := no.getD (idx % 11) 0
  if j < 99 then .identical p q else .monotone p q

def check (k u : Nat) (prior : Array Entry) (s : Stamp) (code : Nat) : Prop :=
  let S := s.2.2.toFinset
  let v := nextQuota u s.1
  if code<198 then confirms M T k v S (pair code) else
  let a := code-198
  let rot : Fin 6 := ⟨a % 6,Nat.mod_lt _ (by decide)⟩
  if a/6<atlas.size then
    let cut := atlas.getD (a/6) (sample m0 0 0)
    fits M T k S (TriShort.rotated rot cut)
  else match prior[a/6-atlas.size]? with
  | none => False
  | some e => k ≤ e.cap ∧ v ≤ e.quota ∧
    (∀ w ∈ S, w &&& M = w ∧ pack (undo rot) (pack (rows rot) w) = w) ∧ S.image (pack (rows rot)) = e.wires

instance (k u : Nat) (prior : Array Entry) (s : Stamp) (code : Nat) : Decidable (check k u prior s code) := by
  unfold check
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

def certified (pred : Stamp → Nat → Prop) [∀ s, DecidablePred (pred s)] : List Stamp → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,b::bs => decide (pred a b) && certified pred as bs

theorem found {pred : Stamp → Nat → Prop} [∀ s, DecidablePred (pred s)] {ss : List Stamp}
    {codes : List Nat} (h : certified pred ss codes = true) {s : Stamp} (hs : s ∈ ss) : ∃ x, pred s x := by
  induction ss generalizing codes with
  | nil => simp at hs
  | cons a tail ih =>
    cases codes with
    | nil => cases h
    | cons b rest =>
      simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨this,later⟩ := h
      rcases List.mem_cons.mp hs with rfl | inTail
      · exact ⟨b,this⟩
      · exact ih later inTail

def entry (k u : Nat) (ws : List Nat) (prior : Array Entry) (data : List Nat)
    (hu : u ≤ 1 := by decide) (nt : T ∉ ws.toFinset := by decide)
    (tested : certified (check k u prior) ((choices ws).filter (enabled k u)) (tags data) = true := by
      set_option maxRecDepth 100000 in
        set_option maxHeartbeats 0 in
          decide +kernel) : Entry :=
  ⟨k+1,u,ws.toFinset,by
    intro l hl t ht h
    have good : Necessary M T u (k+1) ws.toFinset [] := ⟨l,hl,t,ht,h,by simp [valid]⟩
    obtain ⟨p,hp,allowed,more⟩ := descend hu nt good
    obtain ⟨s,hs,rfl⟩ := reachable hp
    obtain ⟨q,hq,v,hv,run,_⟩ := more
    have quo : nextQuota u s.1 ≤ 1 := by cases s.1 <;> simp [nextQuota,hu]
    have len := RawBounds.cardBound run
    have use : enabled k u s = true := by
      simp only [enabled,Bool.and_eq_true,Nat.ble_eq]
      constructor
      · cases hz : s.1 with
        | false => simp
        | true => have e := allowed hz; simp [e]
      · change s.2.2.toFinset.card ≤ k+1
        change s.2.2.toFinset.card + v ≤ q+1 at len
        omega
    obtain ⟨code,checked⟩ := found tested (List.mem_filter.mpr ⟨hs,use⟩)
    unfold check at checked
    dsimp only at checked
    split at checked
    · exact invalid (pair code) checked hq hv quo run
    · split at checked
      · exact excludes checked hq (hv.trans quo) run
      · split at checked
        · exact checked
        · rename_i e he
          obtain ⟨kb,vb,back,same⟩ := checked
          obtain ⟨cov,hm,hT,qm,qT⟩ := permFacts ⟨(code-198) % 6,Nat.mod_lt _ (by decide)⟩
          have other := permuteMin _ _ (maskCover36 _ (by decide : M < 2^36) cov) hm hT qm qT back run
          rw [same] at other
          exact e.lower q (hq.trans kb) v (hv.trans vb) other⟩

end TriZipped

namespace TriZipValue
open TriCore TriNodes TriZipped

def p5 : Array Entry := [].toArray
def n54 := entry 4 1 [139810,193058,282436,559352,839676,983040] p5 [56653643201807212558,2089899320714336335,531953097329702305,1390358604834895]
def p6 : Array Entry := [n54].toArray
def n53 := entry 5 1 [240,139810,193058,282436,559240,839628,983040] p6 [468391962077038605,1298672877661216769,2415331762544440772,1672014636582531108,1262397987666139182,331487323]
def n52 := entry 5 1 [139810,193058,279620,282436,559352,983040] p6 [5982540578175618564,1297677508349552141,468610223767076371,2847674178948042187,2105046296200093191,1297670509792628782,468603454898616366,1658714840711039034,36053562081549831,2415117517128232394,36046587105017350,829841205524195364,37207482405387782,381868130]
def n51 := entry 5 1 [139810,193058,279620,282436,559240,559352,983040] p6 [36270028248655285,829296045514168399,2414738649473208366,830052689713827250,2415319380591118372,381683803]
def n50 := entry 5 1 [193058,282436,559352,983040] p6 [3620085834621072342,108332711546271208,881914076257633780,36046421375346701,2765122236376423846,36046590875670595,529859163195471352,2847665500937285699,3557773345749470633,186459]
def n49 := entry 5 1 [139810,193058,282436,559352,983040] p6 [4096412139812467474,35322085150413759892,829079427043323918,52397411451344425746,2847677171537807361,2115056327369978642,829067352917176334,2115143824215995809,1658714844003567617,853890102031839886,468603186567972865,3146010750863045707,37207486691965007,782065930896]
def n48 := entry 5 1 [139810,282436,559352,983040,1044480] p6 [3629163404784251666,121950285441889042,829067160616704014,119626976825754386,119591709796468737,121914493847626514,2749694518692419630,530896999042563542,505722697087477773,530862276299897486,1117702401172729914,3542362590808116301,36838052479503856,77552811496]
def p7 : Array Entry := [n53,n52,n51,n50,n49,n48].toArray
def n47 := entry 6 1 [240,3840,61440,139810,279620,559240,983280,986880] p7 [541346783436274586,1008877974155937831,145593266975782927,5729599408006265354,144185797359233174,3134769352507686940,6598125633090555943]
def n46 := entry 6 1 [240,193058,282436,559240,983040] p7 [4113089167708333010,485580949204251602,36099178480298008,485702673186687955,36644536222509071,58275678149806283730,144379106610571732,155708636344140766,181129649907048483,2755833570734908376,541417249307760707,557760396124038117,2847665498722695235,3544860973250714578,186459]
def n45 := entry 6 1 [240,3840,193058,279620,559240,983040,1045026] p7 [5983209006808944740,2738417427053522276,1621313469649258509,1405140787657730049,25953356086953535489,25940751561409981223,26013196377527492609,26025369989625722903,1405756600240618475,33579479058299115556,541769162020665380,1406460476616245263,29629604642208256039,2414193421083450034,30048281346951002127,2414615887257626639,30120761247951687719,486229000231]
def n44 := entry 6 1 [240,3840,193058,279620,456294,559240,983040] p7 [4986787846754127972,1657553516484602022,1621313468013479949,33512586762898139137,1405140690102389258,6931628942804752385,4612090948137066589,18891668248716163095,11889907949683942751,1405756600240617495,37544259015897667620,2041679078741864477,2426596169691000888,2414724193143820355,1419039181838327853,3292554021346267175,2414616071335485531,782065930279]
def n43 := entry 6 1 [240,3840,193058,193266,279620,559240,983040] p7 [4973986730983280740,5752228654768742566,557689898572711996,18824395540278544399,144760129761905998,33579472340129986564,540836775321450532,2018025708027533327,6605848576893460503,1627101321670697044,2019442254933925933,2426595808913661957,563865494786410563,2023453574001539087,2426596453160370232,2414193421083449411,2414616174462679055,782065930279]
def n42 := entry 6 0 [240,3840,193058,279620,559240,855517,983040] p7 [470608680619100277,36820453985302529,36714900919187469,49557198075478793,3354062496919601165,830896736783513636,11940351091188725783,1297723097272664087,1311849622667794455,540696723191085831,1405810063947425920,2847665632193921128,578907054287231151,555315073717506093,2847665494583023631,1420041592749301816,3280222259633068071,2847672066101091096]
def n41 := entry 6 1 [240,139810,282436,559240,983040,1044480] p7 [4120900100144964352,5237582311385740026,49539707670915840,36433429163673604,49539707633167050,58163044856025319459,19792377413808706304,144379108531390914,29231915400880505546,156676046492543408,157626631517790976,2750750050106744878,1311075386259438357,541751501412925475,554383026046548682,1117702398169610298,3544227654586669824,1261817440065686302,498459605754]
def n40 := entry 6 1 [240,139810,279620,559240,986880,1044480] p7 [4129449904630342892,5229032060232160486,58300616337812716,36943604572227588,58195063167020275,29418509195041310759,16415708759207062788,1067751337799731650,166386940371361022,829067194322133028,2760900120177288434,584085132072256652,3157199389592681715,541452436238349453,2291875208824463859,1297670351823616023,2292631612694805735,829471770720426042,266640448688]
def n39 := entry 6 1 [240,3840,139810,279620,559240,1000516,1044480] p7 [6271439717666115684,1009035170143250577,1945572639816812557,1405140790195283969,2702184241614374913,5730478798508419073,1009210971186601993,38775764291036428311,1405756600269978770,40865434518224418852,41363311044501705869,9944018389611791496,1657395676176343044,5028304823808843780,1658275139378782574,41074552971173378094,2090778870021175361,1658644575285715002,46]
def n38 := entry 6 1 [240,3840,139810,279620,559240,983280,1044480] p7 [6271439382658666775,1029500758030377105,1894309035454210076,1426022729673564212,5749733932037609511,1009210971186602077,23429818860632586263,1405756600269978314,5406610413356075044,5874523751185645599,2702230386691334149,22699479162639360004,2703074708118804556,2089934243470800948,2702846267008065551,1658011321238753319,1662180604680206375,644912142382]
def n37 := entry 6 1 [240,3840,139810,279620,559240,983040,1044480,1045026] p7 [36257504031696914,1297054396578294476,46513810470743341079,10161247114617757727,541382062248607819,1406266911058065460,264321087]
def n36 := entry 6 1 [240,139810,193058,282436,559240,983040] p7 [5249194502794715904,5994292261020734214,49539711672281856,469183716694952650,50718283573235086,468638358701082647,57370405683763088128,3363244581820973770,49516128053805212436,2030182579403012119,25738072549360583424,540696342255769667,1672718023326266328,2090779037164181539,25737122287844422400,541540396975659075,554171590170977840,2847665497514735683,3543383229622983424,186459]
def n35 := entry 6 1 [240,139810,193058,279620,559240,983040,986880] p7 [6595698556007368804,49107268043974666362,5728596430063429633,540660662511077377,22709260392280885261,4938014715643507342,5606331012345063442,17964208724605714488,850529728079643795,1874306814456221719,2270834894156427310,29843771829329686586,831301468731569292,44784058715385075735,828926936133842959,3027105794815604751,829771011368095783,309388720151]
def n34 := entry 6 1 [240,139810,193058,279620,282436,559240,983040] p7 [4830010459506849892,22734188626319534246,5728596430063429633,22698370832458057729,4936173898703046669,22726219259627702285,24655748608082294326,848207559522067554,2859997351301539863,33651917338310850639,1298057439266041914,1405932521962696740,2847084703536762919,4847492255974668334,2857358617514371107,1405756600269977679,2857358239555696676,3280344898246621263,91]
def n33 := entry 6 1 [240,3840,193058,279620,559240,983040,991778] p7 [5983209006683115620,1657553516484603086,1873515046429001741,1405140787657730049,22720050546609473537,21617295919134305429,5404724482554273793,22781300514291234839,1405756600269978314,33579482201838770212,541452502168549412,1405932719652827151,17943150654482665511,24428334195222405166,5010026542760353838,22699672771263232016,44533123767972427863,22771924085506127917,44605375082223712354,56]
def n32 := entry 6 1 [240,3840,139810,279620,559240,983040,1045026] p7 [5983209006808944740,2738417427053521041,1873515048404518925,1405140787657730049,22710110961494378497,5728596430063430798,22770604645820735489,22781300514291234839,1405756600269978314,1657967982905995300,5199230046136481828,24441457871892496429,5010026462837891762,22699672771263232016,1658239585638971446,22771924085506127918,2090778870021175361,58]
def n31 := entry 6 1 [240,3840,139810,193058,279620,559240,983040,1045026] p7 [36046500878379026,36264628086376461,25724825152050477092,1621700798843002903,1406038006545625144,541962604387840063,1108643139369012]
def n30 := entry 6 1 [240,3840,139810,193058,279620,456294,559240,983040] p7 [36046500878379026,3368024026798862349,39992369509048563748,1622773918815270948,2270509825379170360,1406513313696847918,1601224218695743]
def n29 := entry 6 0 [240,3840,193058,279620,559240,908765,983040] p7 [469183713549502581,36943599287613441,36714900919187469,49557198075859577,3354064713102110733,830896736783396900,11943622000842405911,1297723097272678423,1098737880925739031,540696336644029449,1405809574325362734,148619672709888058,2415109580167215150,541610760665847923,1406302095543531607,2415114880345626722,310541308]
def n28 := entry 6 1 [240,3840,193058,279620,559240,983040,1044480] p7 [6235410585639702628,1009035170143251836,1873515045778884621,1405140787657730049,8874859192986716161,144748576524950599,540836773249464324,2270224769160132623,8946875958195986455,540502582767127621,1405193701810241540,9944018389192359940,10160191764057710596,5010026542760353796,8864614716010428432,34156214499999250519,8936866030253324340,34228465814250535010,63]
def n27 := entry 6 1 [240,3840,193058,279620,559352,983040] p7 [3725744581105331106,5994503399574573890,18823393096938578850,144197224140693532,18893761907835304705,3323838394366195727,837880671300035492,540696039552759836,844028970697907010,1297723101076830264,158013738796341770,1045627158443073551,153298549872845671,145505008404668472,1634824832728326864,565237068645611559,3148227374894578498,1406302098718619727,782065930762]
def n26 := entry 6 1 [240,3840,139810,279620,559352,983040,1044480] p7 [6271439382658667566,1022634093161128081,1887342529781567516,8658662993742323764,144749014244525126,540836773249464324,2270224968406251535,23351094008573141015,5478629213613593656,5872764523517108253,2703496817978384388,22699479162639360075,5008267003597791308,9080787498128406543,1658239585638971446,38696652367921756206,2090778870021175361,58]
def n25 := entry 6 1 [240,3840,139810,193058,279620,559352,983040] p7 [4973980747670213288,33520609004266627238,1671160438803571210,1894942827244945454,6893463046045646900,44171710078675656796,5404724482554273815,23357743674408613911,1405756600269978314,5199230570262147108,5593435887994998829,2425013156416348216,1874306814456221763,2270834894156427310,2425012872947003450,5008267003597791299,2847805613814085647,3280344898246621263,91]
def n24 := entry 6 1 [240,3840,61440,139810,282436,559352,983040] p7 [4973980383200001209,5704256550592825510,148495883038134331,557268124226152452,5379972758434727951,1013151620862091314,1421924162844620828,144925142362339367,541456788790460420,1405932719652827151,6280410916337078311,5476869762514427979,5872764523517108252,2415266441101058052,1405387413471207491,2847805613814085647,3280344898246621263,91]
def n23 := entry 6 1 [240,3840,61440,139810,279620,559352,699130,983040] p7 [541346787672315941,18843324921294157916,145593132048785431,1658345404992879102,2414000319408265274,2846538976355973172,575857154115]
def n22 := entry 6 1 [240,3840,193058,279620,324676,559240,983040] p7 [4988265650406543460,1009035170143250598,1873515045778884621,27706162612629694465,1405140748344518657,6929302710853650433,1009210971186602077,34453997498612627479,31995841346317368263,1405756600269977630,33867140288894339108,9223442800954142724,1405193849004978180,2846345376456458244,5024821491301244932,2851271592292491630,2286386386621216847,2862952932676603967,3280344898246621258,91]
def n21 := entry 6 1 [240,3840,140018,193058,279620,559240,983040] p7 [4973980388411297892,1681819016557617318,1873515045778884654,1405140804840122369,6939439616967755777,19239782541552592249,5404724207500206103,44110348349517903895,1405756600269978314,1669252887335311396,1887025870431866926,1421483945675563053,2860208457534529575,540502899836502095,1405193847838961668,2846345376456364036,5010026462839025668,2847805613814085648,3280344898246621263,91]
def n20 := entry 6 1 [240,3840,61680,193058,279620,559240,983040] p7 [4973980386196705387,1024009839909523622,1873638216851013660,1405263950141253640,6929306000799041544,144748768145968007,540836773249464324,2270223327779002383,6603737514568130583,153298549827154004,555949011066423300,2285471592947070991,540502960409915455,1405193701810241540,2846345376456458244,5010026462837891076,2847805613814085648,3280344898246621263,91]
def n19 := entry 6 1 [240,3840,193058,279620,559240,838860,983040] p7 [37616510389933297764,1009035170143250598,31381099804310374413,5008020489973557249,27706171650240571393,6930142738893531137,1009210971186602077,18891668249009764375,5008636305563761703,18879723157437069348,4143382748248561700,5008073553954828292,8791097344016896004,2846345732783435780,2415953077472485380,2416375393068359747,2427863193684906051,678937595971]
def n18 := entry 6 1 [240,3840,139810,193058,279620,559240,838860,983040] p7 [36046500878379026,3350906834461394957,40208542291162347556,47415374929918500887,1658345585522038050,2414739036989149230,2847454422928357443]
def n17 := entry 6 1 [240,3840,193058,279620,419430,559240,983040] p7 [4995232096055447652,1657553516484602022,1621313467296253965,33517864419365775361,1405140690102389258,6939440441601488897,4612090948137066589,18458794918907262999,48206935344799622242,1405756600269977623,47919321104336119844,22699162718034817053,1405932720818843706,2847084703536762919,5031154678278369326,2858238037836523886,3292554021694394447,2414616071335485531,782065930279]
def n16 := entry 6 1 [240,3840,139810,193058,279620,419430,559240,983040] p7 [36046500878379026,3363274136566870029,24644101978969913380,5585941590901307428,1658345405043316815,2416375289849434151,3279307199889037391]
def n15 := entry 6 1 [240,3840,139810,279620,282436,559240,983040,1044480] p7 [36257504031696914,144284258171619341,1853530649099657244,2702230188233596957,2108600063696723972,2109620410483079214,1020682070734894]
def n14 := entry 6 1 [240,3840,139810,193058,279620,559240,983040,1044480] p7 [36046500878379026,1297202876560443405,841223281217445911,9945074332539322404,1406038009158615115,588390625578623039,3531508649853892623,129063]
def n13 := entry 6 1 [240,3840,139810,193058,279620,324676,559240,983040] p7 [36046500878379026,3367918473714862093,39992369509048563748,1911004294966999063,39921086452350997582,1658433305794093102,2270500986273683523,781847779395]
def n12 := entry 6 1 [240,3840,61440,139810,279620,559352,699050,983040] p7 [541346797470212134,828750559045118738,840308667932760079,1658134034418509908,2308517665980903482,576725082051717125,3279800606356830223,137295]
def p8 : Array Entry := [n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24,n23,n22,n21,n20,n19,n18,n17,n16,n15,n14,n13,n12].toArray
def n11 := entry 7 1 [240,3840,193058,279620,559240,983040] p8 [3739360931390628364,5992920101119300108,477557640052273674,36099181097543708,474179791419869899,36714903054084111,58487417618056849740,144185868255685076,837880834609430090,57315813712910645263,1302877496252873421,3034701204346183719,1685507379338158738,144801320455432237,156253839631177284,2415108736264708175,546237517164627672,2847665497539901507,3543524001471084876,186459]
def n10 := entry 7 1 [240,3840,139810,279620,559240,983040,1044480] p8 [3719728052167713388,6273867311216824598,660874110423042324,46373114199697648,36943600294037508,40884352099313904,58468805661054470183,19789745547624464624,144185867072719298,833553156842502734,58396783234200401935,1301294199538235635,58611676839770398759,25515249510168730166,187749909963794866,2746949517281599764,144924464151418955,13265564468508780140,541751499244470638,545287869334468848,1658134352799758394,3535079752203319574,1405932660471238242,498459605636]
def n9 := entry 7 1 [240,3840,139810,193058,279620,559240,983040] p8 [60969486515553116840,4983902472860109034,660874110397919910,46373116271684214,469183716116139724,48079455666571558,468638358348761140,59957653300960037542,3358714404357252788,839042032637911672,1297846245129240270,840625218140551464,59477752734745131023,1308155152095558319,3034490398383874087,63658029278639367914,2847670677094384312,2094491061886132722,1658239858755270671,2119366172314005779,1658714843550699583,13289524941854889616,541610763442225518,1417086449186159222,3280222262120233027]
def n8 := entry 7 1 [240,3840,61440,139810,279620,559352,983040] p8 [5228609847666571504,4975985987344873725,1344920056014123260,23574233496587516217,144200480002727964,62664440260454546057,3321947103252477967,1308682988028834299,829155112713723908,61866528752239950492,829770837773340346,61656671745405428024,144185954767380906,2101366083112247584,1658239854191867919,2095176916502933755,2709686331373637695,1020206304017097046,154776094426325031,2749588344689139964,1405809628394166339,544882909748690625,2847665497242105923,3536416758309140765,186459]
def n7 := entry 7 1 [240,3840,61440,139810,279620,559240,983280] p8 [5227554316248054000,4975352668395616448,17661943160286556352,3354060016235509952,144189706563805212,17477344700812945600,1405812632954370063,16360452338340784320,144185866863049156,832040228842682560,16905039183926556687,1300414590236014784,3033600539444191271,16432509174744707264,540696337097597358,1660702757948059840,2090779033842300967,15711933845950329024,187536509379865010,147493128645959872,583870851594592323,543810101962711232,1406302096017356879,782065930432]
def n6 := entry 7 1 [240,3840,61440,139810,279620,559240,983040,991778] p8 [4973981001673068644,3891427914709254310,36258148327114911,468392400113371758,22806246440201906191,497142637331389064,4683766358616336624,829296303119857814,22734434930702465647,1297441854225549962,1325769801565544487,1657734454388531442,2119016761469792332,1658134350299953167,17943361803643861031,17943152561376876718,14021694864328249651,4156512139207211171,3134769799029096587,3134771602915506932,3531508778803575144,3531510599869731574,201066]
def n5 := entry 7 1 [240,3840,61440,139810,279620,559240,983040,983280] p8 [4973980383197778199,20510062385314707648,23239066899966927007,23311546912631431172,64312089110271522831,1297583339489011952,829067192329838596,841351883678316559,8683573735426406463,1665263377921031728,2102342204331663364,1658134350299953167,8647932172751157287,4619607149972239921,144204549601683608,1010148373870682304,4143387179902623984,3134770872770920587,541348819351288397,3531510599869561433,3531510599869731008,201012]
def n4 := entry 7 1 [240,3840,61440,139810,279620,419430,559240,983040] p8 [12216437301827588196,3891427914709020810,36258595003713695,468393259106830712,39725219107072374,63446729477593237852,4685381336712010070,829297625969784982,63807405446630783104,829297729052552964,1297441854224120108,1658803980098150439,2120718295408668800,2090480773521068264,1658136489193754868,14052251725595752487,4618143752467404974,13692122120824453199,13908294901948969099,9950387912812165199,1406302337240324187,1601671025211459]
def n3 := entry 7 1 [240,3840,61440,139810,193058,279620,559240,983040] p8 [4111366241170739300,3891427914709020810,36259608615995686,36259557076371772,468392400113371430,11781434552398931983,4685381342497237280,829297780588607784,829297729048983869,11709623042899491112,1297441854224750882,9441024142007672871,64419753082697048320,64492233095362224180,64781097956173543487,10161248066959681688,8792205725968529487,8827970511259596815,9945056827391686695,4144490910459263055,3134769799029096587,3531508778803558479,186459]
def n2 := entry 7 1 [240,3840,61440,139810,140018,279620,559240,983040] p8 [4112227149812060260,3900786959546921098,46272347975469215,36292811338811444,23269136762784450599,1297583339486517440,1297446604457910276,829071538836807922,834490450084657167,8683573735426406463,21185003050447839415,5729390371951501628,1657588674756575526,2090356657556123700,13548148590198771775,144204549602379928,8684119336169775183,9944211990333464628,9954610243403069479,4144490911688194127,3134769799029096587,3531508778803558479,186459]
def n1 := entry 7 1 [240,3840,4080,61440,139810,279620,559240,983040] p8 [4109096102945638517,4225011137298903178,8250664922799726620,4215633263349309492,20459099324449634343,4945551815988930752,4936438015670099972,8353388358877083663,20356956746552571967,17951947539730061495,8646981689895182412,8719232891466391604,19456236821749561407,18374756882969313463,1657588674756366840,2090356657556123700,4613006929193717823,144204549601683608,4144490909490225231,3134769799029096587,3531508778803558479,186459]
def n0 := entry 7 0 [240,3840,61440,139810,279620,489335,559240,983040] p8 [327057258540451957,36099174407659533,468638355710648321,40884249838453012,61072826269123760129,1119532652576506357,829155110230695972,18847535088801970199,833517972504416292,1299464723691278359,144185952309721365,540696338481283750,2093963218903998510,1659752779876968494,2705223187859574842,5875565761275412608,2415108729587529732,541610761181747701,3280223788809222231,2415109262427691284,381868229]
def p9 : Array Entry := [n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,n0].toArray
def root := entry 8 1 [240,3840,61440,139810,279620,559240,983040] p9 [5227765422534893775,5001002081772060278,652443343460315334,472068798556872301,36099181223372828,497207962981370067,36714901745461263,57422386631550303843,1120835305495260744,857513550925603028,540696036532860956,832423088840896097,1297723104058980415,1661090118996442710,57097881245206978564,1686211161269326038,1405809575034187828,57314357468769408619,1048672106713341516,147598484768747100,2415108736340205647,543932938656865886,2847665501293803587,3559269007980837065,186459]

end TriZipValue


namespace Zero3071

open OneNotParam.Projection124760
open TriNodes CounterCore

def area : Nat := 3505562324211
def coords : List Nat := [40,37,41,36,10,7,11,6,22,19,23,18,28,25,29,24,4,1,5,0]
def wires : List Nat := [240,3840,61440,139810,279620,559240,983040]
def pairs : List (Nat × Nat) := [(5,1),(9,1),(14,2),(5,4),(6,4),(11,8),(17,1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zero : Case 4398046511103 14514288807 Counters3071.wide.toFinset := by
  intro k hk t ht h
  have a : area &&& 4398046511103 = area := by decide
  have ny : 14514288807 &&& area ≠ 0 := by decide
  have nn : 14514288807 &&& area ≠ area := by decide
  obtain ⟨q,u,pay,cu,sol⟩ := h.const a ny nn
  have paid : (Counters3071.wide.toFinset.filter (Cst area)).card = 4 := by decide +kernel
  have pm : pack coords area = M := by decide +kernel
  have pt : pack coords (14514288807 &&& area) = T := by decide +kernel
  have raw := TwinRow.repack coords sol
  rw [pm,pt] at raw
  have includeW : ∀ w ∈ Counters3071.wide.toFinset,
      pack coords (w &&& area) = 0 ∨ pack coords (w &&& area) = M ∨ pack coords (w &&& area) ∈ wires := by decide +kernel
  have small : Sol Z0 M T q u (C M (wires.toFinset : Set Nat)) := by
    apply raw.mono le_rfl le_rfl
    rintro _ ⟨w,hw,rfl⟩
    rcases hw with ⟨v,hv,rfl⟩ | hw
    · rcases includeW v hv with hz | ho | hs
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr ho)
      · exact Or.inl (List.mem_toFinset.mpr hs)
    · rcases hw with rfl | hw
      · exact Or.inr (Or.inl (pack_zero coords))
      · have eq : w = area := hw
        exact Or.inr (Or.inr (eq ▸ pm))
  apply rootCases (cap := 9) M T wires pairs (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) small
  have complete : wires.sublists.filter (fun l => pairs.all (fun p => l.any (fun w => w.testBit p.1 != w.testBit p.2))) = [wires] := by decide +kernel
  intro l hl
  rw [complete,List.mem_singleton] at hl
  subst l
  exact TriZipValue.root.lower

end Zero3071


namespace Closed3071

theorem close : RootGlue.obligation 3071 := by
  apply Counters3071.close
  intro b hb
  have eq : b.val = 0 := by simpa [Counters3071.exceptions] using hb
  rw [eq]
  exact Zero3071.zero

end Closed3071

namespace Q2_2_6_1_1_3
open CreditWords CounterCore ChainWide
def bank := pool 2 2 [10,9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 2 2 3 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨2,2,3,bank,checked⟩
end Q2_2_6_1_1_3

namespace Q2_3_10_1_2_4
open CreditWords CounterCore ChainWide
def bank := pool 2 4 [17,40,50]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 2 4 4 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨2,4,4,bank,checked⟩
end Q2_3_10_1_2_4

namespace Q3_3_142_2_2_6
open CreditWords CounterCore ChainWide
def bank := pool 4 5 [41,100,322,392]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 5 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨4,5,6,bank,checked⟩
end Q3_3_142_2_2_6

namespace Q3_4_1086_2_3_8
open CreditWords CounterCore ChainWide
def bank := pool 6 6 [162,408,1041,2308,3616]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 6 6 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨6,6,8,bank,checked⟩
end Q3_4_1086_2_3_8

namespace Q3_4_1336_2_3_8
open CreditWords CounterCore ChainWide
def bank := pool 5 7 [400,774,1092,2561,3096]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,7,8,bank,checked⟩
end Q3_4_1336_2_3_8

namespace Q3_4_2419_3_3_7
open CreditWords CounterCore ChainWide
def bank := pool 7 5 [540,832,1034,3168,387,2192]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨7,5,7,bank,checked⟩
end Q3_4_2419_3_3_7

namespace Q4_4_34606_3_3_9
open CreditWords CounterCore ChainWide
def bank := pool 8 8 [3592,4208,6276,16425,33858,57472]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 8 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,8,9,bank,checked⟩
end Q4_4_34606_3_3_9

namespace Q4_4_43134_3_3_8
open CreditWords CounterCore ChainWide
def bank := pool 9 7 [1080,1348,4241,14400,40994,49536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,7,8,bank,checked⟩
end Q4_4_43134_3_3_8

namespace Q4_4_51822_3_3_8
open CreditWords CounterCore ChainWide
def bank := pool 9 7 [2372,3096,8338,12384,32809,49536]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 7 8 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,7,8,bank,checked⟩
end Q4_4_51822_3_3_8

namespace Credit3578
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 14 11 [98416,337928,394112,1085698,3673088,8389793,18874948,29372416]
def book : List Chart := [
  ⟨packed 14 11 3786846,[22,33,11,44,66,121],[324,326,325,329,331,330],Q3_4_1086_2_3_8.m⟩,
  ⟨packed 14 11 33084535,[0,22,11,110,44,55,66,132],[324,329,331,330,325,332,333,334],Q4_4_34606_3_3_9.m⟩,
  ⟨packed 14 11 2083098,[44,11,88,33,121],[324,327,329,330,325,328,326],Q3_4_1336_2_3_8.m⟩,
  ⟨packed 14 11 508186,[11,33,44,88],[324,325,326,327,328],Q3_3_142_2_2_6.m⟩,
  ⟨packed 14 11 32403085,[0,33,22,143,110,121,77,99],[324,332,333,334,329,331,327,328],Q4_4_42574_3_3_8.m⟩,
  ⟨packed 14 11 32074877,[0,22,33,44,55,66,143,110,121],[324,326,332,333,334,329,331],Q4_4_43134_3_3_8.m⟩,
  ⟨packed 14 11 13000841,[0,33,77,143],[324,327,328,332,333],Q3_3_278_2_2_5.m⟩,
  ⟨packed 14 11 21389836,[22,33,99,143],[324,327,328,332,334],Q3_3_278_2_2_5.m⟩,
  ⟨packed 14 11 475160,[44,33],[324,327,326,328],Q2_3_10_1_2_4.m⟩,
  ⟨packed 14 11 33051655,[0,11,22,110,132],[324,329,330,331,332,333,334],Q3_4_1070_2_3_7.m⟩,
  ⟨packed 14 11 25066254,[11,33,22,121,132,143,88,99],[324,329,330,331,332,334,327,328],Q4_4_42574_3_3_8.m⟩,
  ⟨packed 14 11 14581131,[0,11,33,77,88,110,121,132,143],[324,327,328,329,330,332,333],Q4_4_51822_3_3_8.m⟩,
  ⟨packed 14 11 3033612,[22,33,99,121],[324,327,328,329,331],Q3_3_278_2_2_5.m⟩,
  ⟨packed 14 11 81944,[33,44],[324,326],Q2_2_6_1_1_3.m⟩,
  ⟨packed 14 11 1984778,[11,33,88,121],[324,327,328,329,330],Q3_3_278_2_2_5.m⟩,
  ⟨packed 14 11 28349543,[22,66,0,55,110,11,132],[331,334,333,325,330],Q3_4_2419_3_3_7.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem close (excluded : ¬ live bopP uopP M60 12 true bank.toFinset) :
    RootGlue.obligation 3578 :=
  original (m := 51266718703) (cap := 12) (ys := [0,1,2,5,33,30,32,18,19,20,24,29,7,11]) (ns := [3,31,35,21,23,27,25,26,9,6,8]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Credit3578

namespace Prime3578
open SemanticStart CreditWords
def bank := Credit3578.bank
def book : List View := [⟨packed 14 11 3786846,[22,33,11,44,66,121],[324,326,325,329,331,330],ordinary Q3_4_1086_2_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 33084535,[0,22,11,110,44,55,66,132],[324,329,331,330,325,332,333,334],ordinary Q4_4_34606_3_3_9.m (by decide +kernel)⟩,
⟨packed 14 11 2083098,[44,11,88,33,121],[324,327,329,330,325,328,326],ordinary Q3_4_1336_2_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 508186,[11,33,44,88],[324,325,326,327,328],ordinary Q3_3_142_2_2_6.m (by decide +kernel)⟩,
⟨packed 14 11 33456015,[22,99,0,77,110,11,88,132,33,121,143],[324,327,329,332,331,334,333,330,328],Solve898864.model⟩,
⟨packed 14 11 13000841,[0,33,77,143],[324,327,328,332,333],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 21389836,[22,33,99,143],[324,327,328,332,334],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 32074877,[0,22,33,44,55,66,143,110,121],[324,326,332,333,334,329,331],ordinary Q4_4_43134_3_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 81944,[33,44],[324,326],ordinary Q2_2_6_1_1_3.m (by decide +kernel)⟩,
⟨packed 14 11 3033612,[22,33,99,121],[324,327,328,329,331],ordinary Q3_3_278_2_2_5.m (by decide +kernel)⟩,
⟨packed 14 11 25066254,[11,33,22,121,132,143,88,99],[324,329,330,331,332,334,327,328],ordinary Q4_4_42574_3_3_8.m (by decide +kernel)⟩,
⟨packed 14 11 14581131,[0,11,33,77,88,110,121,132,143],[324,327,328,329,330,332,333],ordinary Q4_4_51822_3_3_8.m (by decide +kernel)⟩]
def fund := credits book
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank fund := ready (by decide +kernel)
end Prime3578

namespace DenseTools

open SparseIndex LayerCredit SemanticStart
open CreditWords

inductive Mode where
  | cut (v : View)
  | paid
  | plain
  | down

def check (a b k : Nat) (s : State) : Mode → Bool
  | .cut v => decide (HybridTools.Good k s v)
  | .paid => !EmitCredit.scan a b k s.flag s.bank s.credits
  | .plain => !FastStream.scan a b k s.flag s.bank
  | .down => true

def test (a b k : Nat) (s : Nat → State) : Nat → List Mode → Bool
  | _,[] => true
  | i,x::xs => check a b k (s i) x && test a b k s (i+1) xs

def pending : Nat → List Mode → List Nat
  | _,[] => []
  | i,.down::xs => i::pending (i+1) xs
  | i,_::xs => pending (i+1) xs

def Need (k : Nat) (s : Nat → State) : List Nat → Prop
  | [] => True
  | i::xs => point k (s i) ∧ Need k s xs

theorem part (a b k : Nat) (get : Nat → State) (i : Nat) (xs : List Mode)
    (h : test a b k get i xs = true) (more : Need k get (pending i xs)) :
    range k get i (i+xs.length) := by
  induction xs generalizing i with
  | nil =>
    intro j l r
    simp at r
    omega
  | cons x xs ih =>
    simp only [test,Bool.and_eq_true] at h
    have first : point k (get i) := by
      cases x with
      | cut v => exact HybridTools.excluded v (of_decide_eq_true h.1)
      | down => exact more.1
      | paid => exact HybridTools.paid a b k _ (by simpa [check] using h.1)
      | plain => exact HybridTools.bare a b k _ (by simpa [check] using h.1)
    have small : Need k get (pending (i+1) xs) := by cases x <;> first | exact more | exact more.2
    intro j lo hi
    by_cases eq : j=i
    · exact eq ▸ first
    · apply ih _ h.2 small j (by omega)
      simp at hi
      omega

theorem atPoint {k i : Nat} {s : Nat → State} (v : range k s i (i+1)) : point k (s i) :=
  v i (by omega) (by omega)

def model (a b k : Nat) (small : List Nat) (cert : FastStream.verify a b k (pool a b small) = true)
    (nd : (pool a b small).Nodup) : Model :=
  ordinary (⟨a,b,k,pool a b small,FastStream.checked cert⟩ : CounterCore.Machine) nd

def area (xs : List Nat) := xs.foldl (fun n j => n ||| (1 <<< j)) 0

def chart (ys ns : List Nat) (v : Model) : Mode :=
  .cut ⟨packed 14 11 (area ys ||| (area ns <<< 14)),ys.map (fun j => 11*j),ns.map (fun j => 324+j),v⟩

def decode (d stride n : Nat) : List Nat :=
  (List.range (n.log2 / stride + 1)).map fun j =>
    let i := (n >>> (stride*j)) % (1 <<< stride)
    (d >>> (25*(i-1))) % (1 <<< 25)

end DenseTools

namespace Dense3578
open SparseIndex LayerCredit DenseTools
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m1 := model 5 6 8 [194,660,776,1040,1757] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m2 := model 5 7 8 [196,658,2121,3088,3864] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m3 := model 4 4 7 [74,100,136,169] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m4 := model 7 5 8 [296,592,774,2645,3168] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m5 := model 5 3 7 [70,88,144,149] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m6 := model 6 6 8 [134,549,2200,3104,3888] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m9 := model 7 6 8 [530,1029,2852,5176,6208,7288] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m11 := model 4 4 7 [69,134,136,238] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m13 := model 4 6 7 [170,549,776,972] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m14 := model 6 6 8 [146,424,1449,2308,3632] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m16 := model 5 8 8 [330,3141,5640,6160,6548] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m17 := model 5 8 8 [1541,2186,4872,7184,7380] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m19 := model 4 6 7 [41,354,580,904,972] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m21 := model 4 6 7 [41,322,612,904,1004] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m23 := model 3 3 5 [22,36,53] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m24 := model 3 5 6 [81,132,146,228] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m26 := model 4 6 7 [293,546,588,904] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m28 := model 8 7 8 [664,2117,4614,23600,24768,28896] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m29 := model 5 3 6 [70,88,144,149] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m30 := model 3 5 6 [37,130,196,246] (by decide +kernel) (by decide +kernel)
def dictionary := SparseCode.table 25 [98416,337928,394112,1085698,1423626,1479554,3673088,3710210,3771504,4067200,4104066,8389793,8488177,8882161,9475491,9541107,12160241,18874948,18973300,19366900,19960646,20026230,20450884,20488006,20549236,27363061,29372416,30454018,30847874,33045504,33078530]
def make (words price : Nat) := SparsePick.mk 14 11 [3786846,33084535,2083098,508186,33456015,13000841,21389836,32074877,81944,3033612,25066254,14581131] (decode dictionary 5 words) price
def v12 (_ : Nat) : State := ⟨true,Prime3578.bank,Prime3578.fund⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xs11 := [make 947452612706 337314061938993,make 29608874082 337314061939507,make 29641379938 337314061939505,make 947450450017 299931203326289,make 947450482753 299931203326291,make 947453661249 299793764381011,make 947451563073 299931203334449,make 30318450052161 299931203334449,make 947551079489 302130226590515,make 950671641665 335115575423793,make 981810154561 299931203334963,make 952819125313 334977599599409,make 1050529631297 299930666464051]
def v11 (i : Nat) : State := (xs11[i]?).getD ⟨false,[],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xs10 := [make 29608875139 299930666455345,make 29608876162 299930666455347,make 29608975490 299793227510067,make 29610122370 302129687613747,make 29608909922 299930666463505,make 947485118562 299930666463505,make 947591024738 302129689710865,make 29709537378 335115038552849,make 30682615906 299930666464019,make 29613264994 302129152848145,make 947624579170 302129152848145,make 29776646242 334977062728465,make 32830099554 299930129593107,make 29877309538 337313524937489,make 29641380995 299930666455343,make 29641382018 299930666455345,make 29641481346 299793227510065,make 29682441346 334977566036273,make 29641415778 299930666463503,make 948525305954 299930666463503,make 29644525666 302129689719569,make 951985606754 335115038544143,make 30715121762 299930666464017,make 29842706530 334977062727951,make 955206832226 334977062727951,make 32862605410 299930129593105,make 29883600994 337313524937489,make 947452614786 299930666454833,make 947451566145 262547807850289,make 29610973249 264746831106355,make 29708490817 297732179939633,make 30681569345 262547807850803,make 947454709825 262410368896817,make 952819191873 297594204115249,make 1050529697857 262547270979891,make 947452645474 299930666462991,make 950672788545 297732179947791,make 981811301441 262547807858961,make 952820173889 297594204123407,make 953892867137 297594204123407,make 1084889369665 262547270988049,make 981812351074 299930666463505,make 30681568353 262547807850801,make 981813399617 262410368905523,make 1027113979969 262547772199219,make 987178863681 297594204123921]
def v10 (i : Nat) : State := (xs10[i]?).getD ⟨false,[],[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 5 := part 14 11 10 v10 0 [chart [3,5,1,11,8] [0,2,1,5,6,4] m1,.paid,chart [1,3,5,8,11] [0,1,2,3,4,5,6] m2,.paid,chart [1,3,5,11] [0,1,2,6] m3] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_5 : range 10 v10 5 10 := part 14 11 10 v10 5 [.paid,chart [3,2,11,5,6,10,1] [0,5,7,2,6,1] m9,chart [2,5,6,3,1,13,12] [0,2,1,8,10] m4,.paid,chart [2,10,6,11] [0,5,7,2] m11] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_10 : range 10 v10 10 15 := part 14 11 10 v10 10 [.paid,chart [2,5,6,3,11] [0,2,7] m5,chart [1,5,12,10] [0,1,8,9,5,6] m13,chart [2,3,1,6,11,10] [0,2,1,5,7,6] m14,chart [3,6,1,11,8] [0,2,1,5,6,4] m1] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_15 : range 10 v10 15 20 := part 14 11 10 v10 15 [chart [6,3,9,11,8] [0,2,3,4,5,7,1,6] m16,chart [6,3,9,11] [0,2,3,4,5,7] m13,chart [1,3,8,11,9] [0,3,4,5,6,1,2,7] m17,chart [1,3,6,11] [0,1,2,6] m3,chart [3,6,1,11] [0,2,1,5,7,6] m19] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_20 : range 10 v10 20 25 := part 14 11 10 v10 20 [chart [0,6,5,3,1,13,12] [0,2,1,8,9] m4,.paid,.paid,chart [3,1,6,11] [0,2,1,7,6,7] m21,chart [3,1,6,11] [0,2,1,5,6,7] m21] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_25 : range 10 v10 25 30 := part 14 11 10 v10 25 [chart [0,6,5,1,12,10] [0,1,8,9,5,6] m6,.paid,chart [4,3,11] [0,2,5] m23,chart [3,4,8] [0,2,3,4,1] m24,chart [0,4,5,3,8,13,12] [0,2,1,8,9] m4] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_30 : range 10 v10 30 35 := part 14 11 10 v10 30 [chart [2,4,6,3,9,13,12] [0,2,1,8,10] m4,chart [3,4,13,12] [0,2,8,3,4,1] m26,chart [3,4,8] [0,2,3,4,1] m24,chart [3,4,8] [0,2,3,4,1] m24,chart [3,4,8] [0,2,3,4,1] m24] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_35 : range 10 v10 35 40 := part 14 11 10 v10 35 [chart [4,3,11] [0,2,5] m23,chart [2,4,6,3,1,13,12] [0,2,1,8,10] m4,chart [0,4,5,3,13,12,10,11] [0,2,8,9,1,5,6] m28,chart [2,4,6,3,11] [0,2,7] m29,chart [2,4,6,3,11] [0,2,7] m29] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_40 : range 10 v10 40 45 := part 14 11 10 v10 40 [chart [0,12,10] [0,8,9,5,6] m30,chart [4,3,11] [0,2,5] m23,chart [3,4,13,11,8] [0,2,1,5,6,4] m1,chart [3,9,11] [0,3,4,5,7] m30,chart [3,9,13] [0,3,4,8,10] m30] (by decide +kernel) (True.intro)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_45 : range 10 v10 45 46 := part 14 11 10 v10 45 [chart [2,4,6,3,11] [0,2,7] m29] (by decide +kernel) (True.intro)
theorem h10 : range 10 v10 0 46 := (join (join (join b10_0 b10_5) (join b10_10 (join b10_15 b10_20))) (join (join b10_25 b10_30) (join b10_35 (join b10_40 b10_45))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_1 : range 11 v11 1 2 := move 14 11 (len := 1) h10 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_2 : range 11 v11 2 3 := move 14 11 (len := 1) h10 [14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_4 : range 11 v11 4 5 := move 14 11 (len := 1) h10 [27,1,15,28,29,30,31,32,33,34] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_7 : range 11 v11 7 8 := move 14 11 (len := 1) h10 [35,5,19,28,32,36,37,38,39,40] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g11_10 : range 11 v11 10 11 := move 14 11 (len := 1) h10 [41,8,22,42,31,43,44,37,45,40] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_0 : range 11 v11 0 5 := part 14 11 11 v11 0 [chart [3,1,4,11] [0,2,1,5,6,5] m21,.down,.down,chart [3,4,1,11,8] [0,2,1,5,6,4] m1,.down] (by decide +kernel) (⟨atPoint g11_1,⟨atPoint g11_2,⟨atPoint g11_4,True.intro⟩⟩⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_5 : range 11 v11 5 10 := part 14 11 11 v11 5 [chart [1,3,4,8,11] [0,1,2,3,4,5,6] m2,chart [1,3,4,11] [0,1,2,6] m3,.down,chart [0,4,5,3,1,13,12] [0,2,1,8,9] m4,chart [2,4,6,3,1,13,12] [0,2,1,8,10] m4] (by decide +kernel) (⟨atPoint g11_7,True.intro⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b11_10 : range 11 v11 10 13 := part 14 11 11 v11 10 [.down,chart [2,4,6,3,11] [0,2,7] m5,chart [0,4,5,1,12,10] [0,1,8,9,5,6] m6] (by decide +kernel) (⟨atPoint g11_10,True.intro⟩)
theorem h11 : range 11 v11 0 13 := (join b11_0 (join b11_5 b11_10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g12_0 : range 12 v12 0 1 := move 14 11 (len := 1) h11 [0,1,2,3,4,5,6,7,8,9,10,11,12] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b12_0 : range 12 v12 0 1 := part 14 11 12 v12 0 [.down] (by decide +kernel) (⟨atPoint g12_0,True.intro⟩)
theorem h12 : range 12 v12 0 1 := b12_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed : RootGlue.obligation 3578 := Credit3578.close (fun h => h12 0 (by decide) (by decide) (by decide +kernel) Prime3578.validity h)
end Dense3578

namespace SM617aabb9d
open CreditWords CounterCore ChainWide
def bank := pool 5 3 [80,134,152,36]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 3 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,3,6,bank,checked⟩
end SM617aabb9d

namespace Sparse3834
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 8 8 [3084,18048,28688,32992,34834,8520]
def book : List Chart := [
  ⟨packed 8 8 6431,[0,8,32,16,24],[328,324,327],SM617aabb9d.m⟩,
  ⟨packed 8 8 37555,[0,8,32,40,56],[328,325,331],SM617aabb9d.m⟩,
  ⟨packed 8 8 36783,[0,16,24,40,56,8],[325,324,326,327,331],SMf5f5610d9.m⟩,
  ⟨packed 8 8 37235,[0,8,32,40,48],[328,324,331],SM617aabb9d.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 3834 :=
  original (m := 50163878830) (cap := 10) (ys := [2,32,1,7,33,5,11,29]) (ns := [8,26,25,31,3,9,27,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse3834

namespace FastIndexP3834
open SparseIndex LayerCredit
def d := SparseCode.table 16 [24,144,1040,2056,2064,20108,26568,29016,30352,30680,32092,32412,32732,32784,32960,34816,34888,35040,35058,35870,36076,36094,41448,43336,43354,43514,44524,52882,59368,61402,61944,63216,63480,63834,63994,64862,65020,65170,65182,65266,65276,65498]
def v10 (_ : Nat) : State := ⟨true,Sparse3834.bank,CreditStart.entries Sparse3834.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 17 [127145,127625,129673,129643,116997,121093,129901,125129,129225,55539,121075,129629,129753,129819] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 22 [119045,127853,127177,121075,129819,385285,389321,321779,387315,383581,383705,391679,391871,391963,392027,782955,772357,645363,768605,719359,784895,719551,785087,1034501,907507,1014365,1047133,1047229,1112427,1113085,1113279,1108283] else (if i < 64 then SparseCode.table 22 [1112379,1112669,1112793,1112859,1436525,1435849,1440959,1431867,1440059,1440539,1829065,1693939,1825011,1800987,1768379,1927411,1960247,1964637,1931993,1964957,1932059,1964991,2283763,2349367,2292507,2423115,2418989,2423085,2423389,2423773,2423871,2746669] else SparseCode.table 22 [2750765,2751069,2718425,2751453,2718491,2751551,3144363,3128025,3111707,3078971])) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 8 d v8
  (((if i < 96 then (if i < 32 then SparseCode.table 26 [64703,59707,63803,64283,649459,637723,621499,1173815,1145627,1700141,1669915,2686143,2686239,2683195,2685243,2681437,2681561,2685439,2685631,2685723,2685787,3240179,3273015,3271261,3238617,3275263,3275455,3242779,3731757,3730013,3730397,3734015] else (if i < 64 then SparseCode.table 26 [3734207,3734591,3734687,4321581,4319837,4287193,4320221,4323839,4324031,4291355,4291419,4839935,4848127,4848299,4840219,4831787,4848171,4832059,4848475,5372415,5372607,6019625,6011643,5929663,5962431,5995199,6535963,6519643,6912543,7469567,8118533,7989491] else SparseCode.table 26 [8100445,8116829,8043007,8059391,8108543,8515947,8518847,8486175,8510045,8485375,8518143,8485567,8518335,9040203,9038125,9034333,9034717,9009663,9042431,9009855,9042623,9043007,9010335,9615871,9632255,9681407,10812095,12185963,12188669,12154975,12156127,12171869])) else (if i < 128 then SparseCode.table 26 [12188253,12188349,12710219,12708141,12696157,12712541,12712637,12712925,12696639,12679199,12680319,14806013,14801055,14809693,15329595,15325789,15301055,15301887,15301659,15853883,15841885,15826235,16317021,16300761,16317469,16300827,16317759,16874201,16874267,17431211,17397823,17423065] else (if i < 160 then SparseCode.table 26 [17414939,17398587,18999611,18987803,18971579,19495707,20544283,22210803,22199067,22669613,22641983,23247643,23231419,24705629,24705949,24706013,24705983,24706111,25279193,25263005,25279259,25263039,25877209,25869083,25852731,27908573,30009645,30014045,29981661,29948063,30472587,30472797] else SparseCode.table 26 [30456797,30473181,30473245,30456895,30473279,30473535,31030335,31586987,31579101,31571007,31554655,32045503,32567403,32632939,33143513,33127389,33143579,33127487,34265817,34257691,34241339]))) >>> (26*(i % 32))) % (1 <<< 26))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 17 := base (a := 8) (b := 8) (len := 17) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_17 : range 7 v7 17 27 := base (a := 8) (b := 8) (len := 10) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_27 : range 7 v7 27 31 := base (a := 8) (b := 8) (len := 4) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_31 : range 7 v7 31 37 := base (a := 8) (b := 8) (len := 6) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_37 : range 7 v7 37 51 := base (a := 8) (b := 8) (len := 14) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_51 : range 7 v7 51 72 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_72 : range 7 v7 72 81 := base (a := 8) (b := 8) (len := 9) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_81 : range 7 v7 81 105 := base (a := 8) (b := 8) (len := 24) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_105 : range 7 v7 105 160 := base (a := 8) (b := 8) (len := 55) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_160 : range 7 v7 160 181 := base (a := 8) (b := 8) (len := 21) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 181 := (join (join (join b7_0 b7_17) (join b7_27 (join b7_31 b7_37))) (join (join b7_51 b7_72) (join b7_81 (join b7_105 b7_160))))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 7 := SparseFast.move 8 8 (len := 7) h7 (sequence [13,2,3,12,8,2,3,6,10,16,12,20,21,26,11] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_7 : range 8 v8 7 14 := SparseFast.move 8 8 (len := 7) h7 (sequence [13,42,26,15,30,46,58,72,11,90,3,32,48,74,3,98,34,50,62,78,94,1,86,88,102,7,36,52,64,80,90,104,110,112,114,3,38,54,82,92,98,116,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_14 : range 8 v8 14 21 := SparseFast.move 8 8 (len := 7) h7 (sequence [40,84,100,118,17,124,13,126,19,128,130,90,144,158,5,132,134,146,162,174,176,136,148,164,178,1] 61) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_21 : range 8 v8 21 28 := SparseFast.move 8 8 (len := 7) h7 (sequence [150,166,152,168,180,1,124,9,150,1,126,7,166,9,128,190,200,130,192,202,194,204] 91) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_28 : range 8 v8 28 35 := SparseFast.move 8 8 (len := 7) h7 (sequence [138,182,1,142,1,188,1,214,184,142,9,22,140,188,3,226,1,26,9,28,220,230,1,228,1,234,218,30,144,190,192,150,1,222,232,1,226,236,5,32,238,246,228,254,258] 107) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_35 : range 8 v8 35 42 := SparseFast.move 8 8 (len := 7) h7 (sequence [38,242,248,234,256,258,7,264,0,2,260,1,4,6,262,266,264,268] 130) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_42 : range 8 v8 42 49 := SparseFast.move 8 8 (len := 7) h7 (sequence [1,260,5,8,270,260,3,10,262,272,278,12,264,280,42,9,44,7] 135) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_49 : range 8 v8 49 56 := SparseFast.move 8 8 (len := 7) h7 (sequence [46,282,236,5,48,238,292,300,304,284,294,54,242,296,302,304,288,298,1,270,280,14] 150) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_56 : range 8 v8 56 63 := SparseFast.move 8 8 (len := 7) h7 (sequence [16,266,272,268,154,196,5,172,1,212,56,156,198,308,15,274,1,276,58,158,200,202,166,1,310,318,5,60,160,206,312,172,320,322,336,1,340,66,170,208,3,212,326,332,328,276,338,340] 154) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_63 : range 8 v8 63 70 := SparseFast.move 8 8 (len := 7) h7 (sequence [70,7,18,72,282,236,5,74,238,348,356,360,76,286,350,20,82,278,242,268,352,280,358,360,290,354] 174) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_70 : range 8 v8 70 74 := SparseFast.move 8 8 (len := 4) h7 (sequence [90,250,334,254,300,356,92,256,302,358,98,258,304,360] 181) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 74 := (join (join (join b8_0 b8_7) (join b8_14 (join b8_21 b8_28))) (join (join b8_35 (join b8_42 b8_49)) (join b8_56 (join b8_63 b8_70))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 7 := SparseFast.move 8 8 (len := 7) h8 (sequence [45,30,7,42,3,10,32,46,13,0,11,2,72,9] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_7 : range 9 v9 7 14 := SparseFast.move 8 8 (len := 7) h8 (sequence [12,1,62,11,4,74,84,1,78,3,92,14,34,48,1,86,9,6,16,88,94,108,62,78,13,18,36,50,52,42,1,66,98,120,130,5,20,68,100,132,142,146,8,26,70,82,90,104,112,92,136,144,146] 47) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 14 := (join b9_0 b9_7)
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [27] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 3834 := Sparse3834.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse3834.validity run)
end FastIndexP3834

namespace Sparse3962
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 8 8 [720,1052,6240,19458,57472,37128]
def book : List Chart := [
  ⟨packed 8 8 42911,[0,56,16,24,32,8],[329,324,331,325,326],SM3fe46e011.m⟩,
  ⟨packed 8 8 8047,[0,40,48,16,24,8],[324,325,328,327,326],SMf5f5610d9.m⟩,
  ⟨packed 8 8 10979,[0,56,40,48,8],[325,329,327],SM0b169f18b.m⟩,
  ⟨packed 8 8 9879,[0,56,16,32,8],[325,329,326],SM0b169f18b.m⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by decide +kernel)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 10 true bank.toFinset) :
    RootGlue.obligation 3962 :=
  original (m := 16357786575) (cap := 10) (ys := [1,7,0,24,30,2,32,33]) (ns := [25,31,6,8,26,3,9,27]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Sparse3962

namespace FastIndexP3962
open SparseIndex LayerCredit
def d := SparseCode.table 16 [80,136,192,720,1048,1756,3072,3152,3792,7292,7932,19486,19538,20178,20190,23678,37208,37848,38876,39272,56586,57306,57552,60544,61832,62424,62876,63452,63976,64504,64906,64926,65002,65020,65498]
def v10 (_ : Nat) : State := ⟨true,Sparse3962.bank,CreditStart.entries Sparse3962.book⟩
def v9 (i : Nat) : State := nextState 8 8 4 6 6 d v10
  ((SparseCode.table 17 [129207,113087,129471,64039,129575,121125,129399,121445,113287,129671,31491,97027] >>> (17*(i % 32))) % (1 <<< 17))
def v8 (i : Nat) : State := nextState 8 8 4 6 7 d v9
  (((if i < 32 then SparseCode.table 22 [227775,127527,129575,239909,256375,252383,64259,324135,326183,389671,391719,383269,391639,383589,375463,391847,293635,359171,651815,653863,782887,776485,768375,776805,768647,752295,588547,719619,907557,915831,916055,899775] else SparseCode.table 22 [916159,1235557,1227399,1243783,1292991,1211139,1439775,1440095,1436023,1423583,1439967,1440255,1342211,1637123,1923719,1931911,1915651,2226879,2177795,2521859,2685759,2685783,2677645,2669535,2685919,3013439,3005325,2997215,3013599]) >>> (22*(i % 32))) % (1 <<< 22))
def v7 (i : Nat) : State := nextState 8 8 4 6 7 d v8
  (((if i < 64 then (if i < 32 then SparseCode.table 24 [127527,239909,64259,381221,389495,387551,375487,764197,911839,899295,817923,1112835,1374979,1700671,1698647,1693759,1694591,1686413,1670111,1894693,1898967,1899095,1898599,1899175,2218277,2210471,2452069,2439939,2808421,2784003,3008983,2988287] else SparseCode.table 24 [2996479,3004671,2915075,3209987,3496615,3504807,3488515,3750659,4094723,4258623,4258647,4250509,4242527,4258911,4578189,4570207,4843813,4839799,4831335,5433957,5429895,5405443,5745015,5724415,5569283,5831427,6216327,6208167,6191875,6454019,6716163,6937485]) else (if i < 96 then SparseCode.table 24 [6929375,6913119,7465335,7452895,7453375,8251543,8513687,8772287,9648899,9821069,9812959,10187167,10154715,10088967,10172639,10025731,10434783,10287875,10606815,10517251,10869023,10836731,10844923,10779395,11197179,11221503,11074307,11336451,11598655,11590719,11598911,11582431] else (if i < 128 then SparseCode.table 24 [11598815,11918221,11910111,11893759,12122815,12647231,12639199,12647391,13056771,13171519,13163405,13491085,13728599,13720461,13753229,13712351,13728735,13745119,13745247,13982605,14015373,14015533,14007263,14219359,14220223,14220343,14195679,14203871,14212063,14220255,14220319,14482527] else SparseCode.table 24 [14482423,15129485,15121375,15293407,15301599,15326175]))) >>> (24*(i % 32))) % (1 <<< 24))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 13 := base (a := 8) (b := 8) (len := 13) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_13 : range 7 v7 13 43 := base (a := 8) (b := 8) (len := 30) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_43 : range 7 v7 43 92 := base (a := 8) (b := 8) (len := 49) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_92 : range 7 v7 92 98 := base (a := 8) (b := 8) (len := 6) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_98 : range 7 v7 98 121 := base (a := 8) (b := 8) (len := 23) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_121 : range 7 v7 121 134 := base (a := 8) (b := 8) (len := 13) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 134 := (join (join b7_0 (join b7_13 b7_43)) (join b7_92 (join b7_98 b7_121)))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 5 := SparseFast.move 8 8 (len := 5) h7 (sequence [13,0,1,2,6,14,5,8,1] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_5 : range 8 v8 5 10 := SparseFast.move 8 8 (len := 5) h7 (sequence [10,16,1,4,1,20,22,1,24,17,0,5,46,1] 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_10 : range 8 v8 10 15 := SparseFast.move 8 8 (len := 5) h7 (sequence [1,50,1,2,38,48,9,40,60,1,52,56,5,50,72,1] 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_15 : range 8 v8 15 20 := SparseFast.move 8 8 (len := 5) h7 (sequence [46,74,1,4,1,68,70,7,54,58,76,1,78,80,5,10,46,1] 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_20 : range 8 v8 20 25 := SparseFast.move 8 8 (len := 5) h7 (sequence [5,96,1,16,3,98,108,1,102,5,104,116,1] 51) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_25 : range 8 v8 25 30 := SparseFast.move 8 8 (len := 5) h7 (sequence [118,1,112,114,24,5,106,120,122,124,6,14,38,48,96,5,8,98,10,132] 62) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_30 : range 8 v8 30 35 := SparseFast.move 8 8 (len := 5) h7 (sequence [42,12,136,1,46,1,52,56,102,72,118,1,50,50] 69) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_35 : range 8 v8 35 40 := SparseFast.move 8 8 (len := 5) h7 (sequence [104,142,1,54,58,106,1,78,124,144,15] 72) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_40 : range 8 v8 40 45 := SparseFast.move 8 8 (len := 5) h7 (sequence [108,16,132,3,18,1,156,134,5,164,5,178,1,20,158,162,68,112,1,166,174,180,182,7] 82) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_45 : range 8 v8 45 50 := SparseFast.move 8 8 (len := 5) h7 (sequence [22,114,24,166,5,72,1,116,118,76,120,5,200,1] 97) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_50 : range 8 v8 50 55 := SparseFast.move 8 8 (len := 5) h7 (sequence [78,208,3,122,124,1,26,82,184,1,32,9,88,130,1,28,84,216,32,3,186,3,198,34,86,126,218,220,3,194,230,232,186,11] 105) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_55 : range 8 v8 55 60 := SparseFast.move 8 8 (len := 5) h7 (sequence [36,222,226,88,1,190,236,1,244,248,128,224,130,192,196,198,246,250,202,1,210,1,94,92,146,258,212,214,5,148,260,94,204,262,266] 127) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_60 : range 8 v8 60 61 := SparseFast.move 8 8 (len := 1) h7 (sequence [206,264] 134) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 61 := (join (join (join b8_0 (join b8_5 b8_10)) (join b8_15 (join b8_20 b8_25))) (join (join b8_30 (join b8_35 b8_40)) (join (join b8_45 b8_50) (join b8_55 b8_60))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 5 := SparseFast.move 8 8 (len := 5) h8 (sequence [13,0,31,10,9,2,4,14,16,36,38,9,18,20,40,5,28,50,3] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_5 : range 9 v9 5 10 := SparseFast.move 8 8 (len := 5) h8 (sequence [6,3,22,42,56,9,8,44,10,58,80,1,26,46,66,5,68,28,1,92,1,48,70,50,94,1] 38) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_10 : range 9 v9 10 12 := SparseFast.move 8 8 (len := 2) h8 (sequence [12,32,52,1,88,90,7,34,54,74,1,96,1,100,102,3] 52) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 12 := (join b9_0 (join b9_5 b9_10))
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 1 := SparseFast.move 8 8 (len := 1) h9 (sequence [23] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 1 := b10_0
theorem closed : RootGlue.obligation 3962 := Sparse3962.finish (fun run => h10 0 (by decide) (by decide) (by decide +kernel) Sparse3962.validity run)
end FastIndexP3962

namespace SparseGuide

open LayerCredit SparseIndex
open OneNotParam.Table124760 ChainWide EmitCredit

abbrev Raw := Bool × List Nat

def extend (p : State) (r : Raw) : State :=
  ⟨r.1,r.2,FastCredit.advance p.flag r.1 p.bank r.2 p.credits (FastCredit.frames p.bank p.credits)⟩

theorem validNext {p : State} {r : Raw} (ok : Valid p.flag p.bank p.credits) :
    Valid r.1 r.2 (extend p r).credits := by
  unfold extend
  simp only [FastCredit.advance_eq]
  exact advanced ok

def four (z : Nat) : Four :=
  let x := z % 512
  let y := z/512
  ⟨x,324+x,y,324+y⟩

def one (p : State) (r : Raw) (e : Credit) :=
  FastCredit.advance p.flag r.1 p.bank r.2 [e] (FastCredit.frames p.bank [e])

def marked (k tag : Nat) (library : Nat) (p : State) (r : Raw) : Bool :=
  if tag = 0 then false else
  if tag ≤ p.credits.length then
    match p.credits[tag-1]? with
    | some e => !(FastCredit.accepts k r.2 (one p r e))
    | none => false
  else
    verify r.2 (four ((library >>> ((tag-1-p.credits.length)*18)) % 262144))

theorem cannot {k tag library p r} (ok : Valid p.flag p.bank p.credits)
    (nd : r.2.Nodup) (live : live bopP uopP M60 k r.1 r.2.toFinset) :
    marked k tag library p r = false := by
  unfold marked
  split
  · rfl
  split
  · split
    · rename_i e he
      have mem := List.mem_of_getElem? he
      have small : Valid p.flag p.bank [e] := by
        intro x hx
        exact List.mem_singleton.mp hx ▸ ok e mem
      have valid : Valid r.1 r.2 (one p r e) := by
        unfold one
        rw [FastCredit.advance_eq]
        exact advanced small
      simp [FastCredit.accepted nd live valid]
    · rfl
  · cases gate : verify r.2 (four ((library >>> ((tag-1-p.credits.length)*18)) % 262144))
    · rfl
    · exact (verified r.2 _ gate live).elim

def raw (k : Nat) (ps : List State) : List (State × Raw) :=
  ps.flatMap fun p => (kidsL p.flag k p.bank).map fun r => (p,r)

def filter (k width : Nat) (library : Nat) : List (State × Raw) → Nat → List State
  | [],_ => []
  | (p,r)::rest,data =>
    if marked k (data % (1<<<width)) library p r then filter k width library rest (data>>>width)
    else extend p r :: filter k width library rest (data>>>width)

theorem keep {k w lib} {p : State} {r : Raw} (ok : Valid p.flag p.bank p.credits)
    (nd : r.2.Nodup) (run : live bopP uopP M60 k r.1 r.2.toFinset) :
    ∀ xs data, (p,r) ∈ xs → extend p r ∈ filter k w lib xs data := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨x,y⟩
    intro data member
    rcases List.mem_cons.mp member with eq | later
    · cases eq
      rw [filter, cannot ok nd run]
      simp
    · have tail := ih (data>>>w) later
      rw [filter]
      split
      · exact tail
      · exact List.mem_cons_of_mem _ tail

def gen (k width : Nat) (library : Nat) (ps : List State) (data : Nat) :=
  filter k width library (raw k ps) data

theorem step {k w lib data} {ps known : List State} (ng : noGoal ps = true)
    (eq : gen (k+1) w lib ps data = known) (closed : Closed (k+1) known) : Closed (k+2) ps := by
  intro p hp nd ok h
  have ne : p.bank ≠ [M60] := by
    intro eq
    have caught := List.all_eq_true.mp ng p hp
    simp [eq] at caught
  obtain ⟨r,hr,nd',tail⟩ := step_kidsL nd h ne
  have found : (p,r) ∈ raw (k+1) ps := List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
  have child := keep (w := w) (lib := lib) ok nd' tail _ data found
  apply closed (extend p r) _ nd' (validNext ok) tail
  exact eq ▸ child

theorem move (w : Nat) (lib : Nat) (data : Nat) {k n get next lo len}
    (h : range (k+1) next 0 n) (indices : List Nat)
    (small : indices.all (fun i => Nat.blt i n) = true) (goal : noGoal (rows get lo len) = true)
    (eq : gen (k+1) w lib (rows get lo len) data = indices.map next) :
    range (k+2) get lo (lo+len) := used (step goal eq (followed h indices small))

end SparseGuide

namespace SM0b13bea82
open CreditWords CounterCore ChainWide
def bank := pool 2 2 [10,9,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 2 2 3 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨2,2,3,bank,checked⟩
end SM0b13bea82

namespace SM3ad918413
open CreditWords CounterCore ChainWide
def bank := pool 4 2 [38,40,20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 4 2 4 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨4,2,4,bank,checked⟩
end SM3ad918413

namespace SM7b74d0c51
open CreditWords CounterCore ChainWide
def bank := pool 5 4 [208,262,280,164]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 5 4 6 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨5,4,6,bank,checked⟩
end SM7b74d0c51

namespace SM82444b221
open CreditWords CounterCore ChainWide
def bank := pool 7 5 [834,1552,2144,3084,392]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 5 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨7,5,7,bank,checked⟩
end SM82444b221

namespace SM84f46e3cb
open CreditWords CounterCore ChainWide
def bank := pool 10 5 [6176,8384,10758,17152,20632,1044]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 10 5 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨10,5,9,bank,checked⟩
end SM84f46e3cb

namespace SM9aa6e4777
open CreditWords CounterCore ChainWide
def bank := pool 9 3 [1120,1286,2136,2432,532]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 9 3 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨9,3,7,bank,checked⟩
end SM9aa6e4777

namespace SMc708d279e
open CreditWords CounterCore ChainWide
def bank := pool 7 7 [800,3138,6192,8256,12300,1672]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 7 7 9 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨7,7,9,bank,checked⟩
end SMc708d279e

namespace SMd482a670f
open CreditWords CounterCore ChainWide
def bank := pool 8 4 [1176,1568,2240,2566,276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : goodBank 8 4 7 bank = true := FastStream.checked (by decide +kernel)
def m : Machine := ⟨8,4,7,bank,checked⟩
end SMd482a670f

namespace Boost4026
open CreditWords CreditStart CounterCore
open OneNotParam.Table124760 OneNotParam.Projection124760 PaidStep
def bank := pool 11 9 [12400,136196,245888,327746,532616,788224,35360]
def case0 : Chart := ⟨packed 11 9 59577,[0,27,63,36,45],[327,324,328,326],SM7b74d0c51.m⟩
def case1 : Chart := ⟨packed 11 9 576393,[0,27,63,72,81],[327,324,328,332],SM7b74d0c51.m⟩
def case2 : Chart := ⟨packed 11 9 270199,[0,36,45,72,81,18,90,9,54],[324,325,331],SM9aa6e4777.m⟩
def case3 : Chart := ⟨packed 11 9 797563,[0,72,81,36,45,27,9,54],[324,332,326,331],SMd482a670f.m⟩
def case4 : Chart := ⟨packed 11 9 877019,[0,9,27,63,72,36,54],[327,329,331,332,326],SM82444b221.m⟩
def case5 : Chart := ⟨packed 11 9 264706,[9,81],[324,331],SM0b13bea82.m⟩
def case6 : Chart := ⟨packed 11 9 802687,[0,36,45,72,81,27,18,90,9,54],[324,326,332,325,331],SM84f46e3cb.m⟩
def case7 : Chart := ⟨packed 11 9 720061,[0,18,27,63,36,45,90],[327,324,328,330,325,326,332],SMc708d279e.m⟩
def case8 : Chart := ⟨packed 11 9 6180,[18,45],[324,325],SM0b13bea82.m⟩
def case9 : Chart := ⟨packed 11 9 912331,[0,9,27,63,72,81,54],[327,324,328,329,331,332,326],SMc708d279e.m⟩
def case10 : Chart := ⟨packed 11 9 6197,[0,36,45,18],[324,325],SM3ad918413.m⟩
def case11 : Chart := ⟨packed 11 9 264963,[0,72,81,9],[324,331],SM3ad918413.m⟩
def book : List Chart := [case0,case1,case2,case3,case4,case5,case6,case7,case8,case9,case10,case11]
theorem shape0 : CreditStart.Fits bank.toFinset case0 := by decide +kernel
theorem shape1 : CreditStart.Fits bank.toFinset case1 := by decide +kernel
theorem shape2 : CreditStart.Fits bank.toFinset case2 := by decide +kernel
theorem shape3 : CreditStart.Fits bank.toFinset case3 := by decide +kernel
theorem shape4 : CreditStart.Fits bank.toFinset case4 := by decide +kernel
theorem shape5 : CreditStart.Fits bank.toFinset case5 := by decide +kernel
theorem shape6 : CreditStart.Fits bank.toFinset case6 := by decide +kernel
theorem shape7 : CreditStart.Fits bank.toFinset case7 := by decide +kernel
theorem shape8 : CreditStart.Fits bank.toFinset case8 := by decide +kernel
theorem shape9 : CreditStart.Fits bank.toFinset case9 := by decide +kernel
theorem shape10 : CreditStart.Fits bank.toFinset case10 := by decide +kernel
theorem shape11 : CreditStart.Fits bank.toFinset case11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validity : EmitCredit.Valid true bank (entries book) := by
  have v : valid M2 M60 1 bank.toFinset (entries book) := prepare (by
    intro x h
    simp only [book,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape0
    · exact shape1
    · exact shape2
    · exact shape3
    · exact shape4
    · exact shape5
    · exact shape6
    · exact shape7
    · exact shape8
    · exact shape9
    · exact shape10
    · exact shape11)
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := v e he
  exact ⟨⟨h1,h2,h3⟩,h4⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish (excluded : ¬ live bopP uopP M60 11 true bank.toFinset) :
    RootGlue.obligation 4026 :=
  original (m := 46903593707) (cap := 11) (ys := [0,18,24,30,1,7,19,33,5,11,29]) (ns := [6,25,31,3,9,21,27,23,35]) (xs := bank)
    (by decide +kernel) (noBuild (by decide +kernel) (by decide +kernel) excluded)
end Boost4026

namespace GuidedBoostIndex4026
open SparseIndex LayerCredit
def lib := (SparseCode.table 60 [1302034233986563,288542645110715080,103583272485847500,55345029106924033,115372520])
def d := SparseCode.table 20 [672,12320,12912,47728,171556,248480,253604,260848,262752,340082,363106,375410,499302,508640,510690,515814,522994,532608,536824,537600,567976,572152,668812,704172,780968,785144,786092,786944,788256,794688,796552,800624,800760,823072,831400,835440,860362,864506,866162,866298,895722,899834,900978,923396,931700,931724,931836,958244,966516,966572,996606,997238,997326,997374,1032054,1036192,1040292,1043178,1044392,1048560]
def v11 (_ : Nat) : State := ⟨true,Boost4026.bank,CreditStart.entries Boost4026.book⟩
def v10 (i : Nat) : State := nextState 11 9 12 6 7 d v11
  ((SparseCode.table 26 [61940921,62465209,66733491,50062777,66315705,66839993,66613147,65716609,49111433,65888649,65571209,30975239,64529671,62686385,62477465,66831797,66749847,66860509] >>> (26*(i % 32))) % (1 <<< 26))
def v9 (i : Nat) : State := nextState 11 9 12 6 8 d v10
  (((if i < 64 then (if i < 32 then SparseCode.table 32 [32686465,24469897,32858505,32541065,32023815,33334707,33347065,33128347,33277365,33195415,33306077,200426931,200533433,200306587,199934337,183329161,200106377,199788937,165192967,198747399,196912563,196706203,201049525,200967575,201078237,368305593,401860025,401633179,392872321,367878537,401432969,401115529] else SparseCode.table 32 [332965127,400073991,393987509,393905559,385615293,385527711,402404829,468742043,468369793,468224393,433628423,467182855,465130649,469501367,469403031,469532639,602966409,568894727,602449159,601654449,601445529,595314101,603719095,603620759,595342813,603750367,804286363,803914113,787308937,803768713,735618311,802727175]) else (if i < 96 then SparseCode.table 32 [800883889,800674969,788252085,805045687,804947351,788280797,771522527,938131841,921526665,938303881,903390471,935101617,901338265,934900921,939247029,905721309,971547911,1005102343,1000113329,1004098713,1002079639,997911967,1006300575,1006384605,1107136441,1105765639,1104970929,1104762009,1107142069,1106937239,1107164637,1239983367] else (if i < 128 then SparseCode.table 32 [1273537799,1272743089,1272534169,1266402741,1258137013,1274709399,1266431453,1258159581,1390978311,1406960817,1389974681,1392149911,1392260573,1509486523,1508428169,1507624113,1507447993,1509672373,1509623223,1509881341,1677258683,1676200329,1675396273,1658410137,1675220153,1677444533,1660585367,1677395383,1660696029,1677653501,1807467957,1807386007] else SparseCode.table 32 [1811690973,1794971039,1811748255,1944684937,1945879989,1929020823,2138736023,2130458077,2113689055,2280319369,2277315769,2414733705]))) >>> (32*(i % 32))) % (1 <<< 32))
def v8 (i : Nat) : State := nextState 11 9 12 6 9 d v9
  (((if i < 224 then (if i < 96 then (if i < 32 then SparseCode.table 36 [32548103,31237555,33443771,33347065,33128347,31098263,29027743,33222047,33306077,284206343,284992947,285114361,284786587,285058485,284853655,285081053,569419015,570205619,566023673,569999259,565953973,561882549,570066327,565982685,561905117,829465863,838641075,838653433,830113175,830223837,1106299273,1107076531] else (if i < 64 then SparseCode.table 36 [1107088889,1106911163,1107019189,1098548631,1106970039,1098659293,1107228157,1406981625,1406762907,1404814773,1404732823,1392309757,1409086973,1409037789,1392328607,1675198363,1669055925,1677518263,1677362583,1669084637,1660772255,1945879989,1912427965,2210039191,2205955549,2197575135,2482170249,2750802313,3014836609,3002425737,3019202953,3018885513] else SparseCode.table 36 [2984813831,3018368263,3015427509,3015345559,3011249597,3011162015,3019650525,3287466369,3279249801,3287320969,3253249287,3286803719,3286017459,3285811099,3279668661,3288073655,3287975319,3279697373,3271327711,3555901825,3547685257,3556073865,3538461959,3554452915,3539744221,3790120199,3823674631,3818694067,3820651927,3816484255,4059402169,4058555655])) else (if i < 160 then (if i < 128 then SparseCode.table 36 [4057769395,4057563035,4059932085,4059727255,4059954653,4326991111,4360545543,4359759283,4359552923,4353410485,4345144757,4361717143,4353439197,4345167325,4612203783,4628194739,4613375383,4613486045,4863871369,4863075763,4862910395,4865115573,4865066423,4865324541,5166395323,5165861257,5165065651,5148082075,5164900283,5167105461,5150246295,5150356957] else SparseCode.table 36 [5431346613,5431264663,6031050135,6022772189,6772932993,6776981897,6742910215,6776464647,6773441943,6769258399,7108477313,7096066441,7044900103,7112008967,7092290997,7108986263,7079755743,7376912769,7364501897,7381279113,7346889991,7373325757,7348172253,7548216583,7581771015,7578759071,7574580639,7851052985,7850206471,7847388597,7847183767,7843205053]) else (if i < 192 then SparseCode.table 36 [7843000223,7851605469,8118641927,8185750791,8166032821,8149378485,8182728087,8161854909,8420631815,8417609111,8656056251,8655522185,8652572085,8652522935,8648394173,8648339391,8656975357,8954480023,8983938493,8950296479,8958784989,9520809405,9780868573,10535223681,10517783815,10516780185,10769442055,10802996487,10799973783,10795806111,11054654727,11053651097] else SparseCode.table 36 [11055826327,11306856379,11306322313,11305342137,11307582903,11307517367,11307810815,11608846267,11608312201,11590522009,11607332025,11592697239,11592826847,11844263871,12934227207,12933747865,12930790877,13185894793,13185615025,13185438905,13182420405,13186631095,13186565559,13182629373,13186859007,13487884681,13487604913,13470618777,13487428793,13484410293,13471745431,13467661789]))) else (if i < 352 then (if i < 288 then (if i < 256 then SparseCode.table 36 [13484619261,13471875039,13750748597,13754860951,13752874461,13740348831,14021281205,14008616343,13991747519,14289634711,14285559263,15694389641,15668389127,15667385497,15661282781,15903270151,15965390001,16138151175,16171705607,16170910897,16170701977,16172975543,16156304821,16172877207,16164618207,16156327389,16473695495,16472691865,16466589149,16709119931,16708585865,16707781809] else SparseCode.table 36 [16707605689,16701441461,16709846455,16709780919,16701650429,16693297151,17009562777,17036985781,17003460061,16995090399,17301226933,17498185663,17842210199,17817173983,19158050055,19186615473,19393777593,19376153863,19392136369,19375150233,19391935673,19394307509,19360783869,19694920967,19693917337,19721340341,19687814621,19929811337,19929007281,19928806585,19928831161,19931055541]) else (if i < 320 then SparseCode.table 36 [21122266589,21507927995,21505017009,21506938041,21503888831,21508083135,21508322813,21807006897,21792117913,21808927929,21791147415,21789076895,21793271199,21805878719,21793355229,22042832287,22044929439,22045013469,22036682143,22045070751,22328018327,22325947807,22613398713,22849531323,23687898375,23687103665,23686894745,23680886197,23689282999,23689069975,23680908765,23923847099] else SparseCode.table 36 [23923033265,23914435737,23922857145,23924155829,23915562391,23923983799,23924252157,24190494133,24190289303,24192652797,24188360095,24192554399,24192613853,24461026741,24452433303,24763027387,24758617495,24754650589,24746278367,25029317817,25266359739,25534459835,25533646001,25533469881,25530451381,25526379957,25534596535,25526476285,25835635889,25818649753,25835459769,25832441269])) else (if i < 416 then (if i < 384 then SparseCode.table 36 [25828369845,25819776407,25815692765,25832650237,25811615197,25828466173,26098779573,26086319541,26102891927,26100905437,26096768415,26369312181,26365240757,26356647319,26637665687,26633590239,26906101143,26902017501,27950378939,27949565105,27949388985,27950515639,27950773757,28233598359,28227474847,28787414201,29325052297,29324248241,29307294905,29324072121,29324088505,29326296501] else SparseCode.table 36 [29309728253,29560177841,29551613113,29560001721,29560009913,29552739767,29561128375,29552997885,29561386493,29827515829,29829821949,29821449663,29829838271,30096877961,30098048437,30089610679,30097999287,30098257405,30395794871,30391858685,30383494655,30667393417,30666601657,30936074633,31237654921,31253419161,31236674745,31472780465,31464182937,31455827129,31472604345,31472612537]) else (if i < 448 then SparseCode.table 36 [31465309591,31456953783,31465420253,31457211901,31740118453,31723259287,31725467101,31717135775,31725524383,31734052287,31975901577,31977096629,31977047479,31977305597,32277916041,32270615959,32262260151,32270726621,32262518269,32576800151,32572716509,32564336095,32814852489,32813946041,33351920009,33885533661,33881347551,33873008031,34157029769,34653042109,35529590167,35767642505] else SparseCode.table 36 [36841729467,36874032313,37102515645])))) >>> (36*(i % 32))) % (1 <<< 36))
def v7 (i : Nat) : State := nextState 11 9 12 6 8 d v8
  (((if i < 224 then (if i < 96 then (if i < 32 then SparseCode.table 36 [32286131,23758231,22736287,24833439,31149503,24917469,166516217,166297499,165342623,167572989,159203231,448425919,1224517043,1224638457,1224351675,1224582581,1220183447,1224410551,1224678909,1374584825,1374257051,1373480373,1373275543,1371455485,1375649789,1371357087,1375600093,1508474779,1505600949,1509860791,1509590423,1505623517] else (if i < 64 then SparseCode.table 36 [1501486495,1644012981,1627315645,1778302971,1775928727,1774058973,1769881055,2029968827,2180818355,2178733561,2178663861,2176689589,2172290455,2170303965,2178872829,2168323549,2176785917,2343359993,2347335579,2342241717,2329781685,2346354071,2336028157,2344416765,2447998875,2449270199,2440930741,2449114519,2445107103,2440953309,2612774325,2579322301] else SparseCode.table 36 [2715452823,2713474527,2849670551,2847684061,3372000691,3372013049,3371835323,3371894199,3372152317,3537536407,3669767645,4051312571,4055532951,4051371447,4055643613,4051629565,4208625047,4219270653,4340856285,4611278231,4609291741,4605105631,4730317193,4998949257,5295031733,5427230205,5695665661,5829834205,6198883773,8068834567,8085611783,8084172703])) else (if i < 160 then (if i < 128 then SparseCode.table 36 [8082091423,8219829511,8218584501,8218379671,8216498109,8216293279,8220704221,8354047239,8387601671,8377845173,8369579445,8386151831,8375764413,8505042183,8503592343,8622492041,8621114805,8621065655,8619034045,8623420925,8772027799,8786806205,8769941407,8774235613,9055241661,9185277405,9562006791,9593202099,9679447303,9696224519,9695962547,9695756187] else SparseCode.table 36 [9696970167,9688688053,9696871831,9692807135,9688710621,9847219463,9843783133,9964669321,9964398003,9964232635,9961194933,9965405623,9965340087,9961403901,10115186587,10112218589,10108043231,10261087669,11189396743,11203814835,11298448647,11306575283,11290942973,11457832199,11454395869,11575282057,11575010739,11975566771,11974430143,12143338931,12127470999,12125400479]) else (if i < 192 then SparseCode.table 36 [12244938143,12649014535,12648752563,12648546203,12645672373,12649874871,12649661847,12645694941,12783251387,12782970291,12774375323,12782804923,12784084405,12775490967,12916204981,12916000151,13219778491,13215892887,13211925981,13454675387,13588276659,13588111291,13585073589,13581002165,13589218743,13581098493,13739065243,13752845749,13736097245,13732019677,13884966325,13872506293] else SparseCode.table 36 [14155416983,14796517307,14796236211,14796070843,14946043287,15333107123,15332941755,15325660599,15325918717,15466218933,15766062519,15762126333,16155462025,16297590683,16289243067,16422438295,16869242333,17732510983,17749288199,17747849119,17745767839,17900283143,17898833303,18017733001,18016306615,18014220223,18167268759,18165182367,18554594567,18688812295,18704344501,18846827957]))) else (if i < 352 then (if i < 288 then (if i < 256 then SparseCode.table 36 [18855167415,18840780799,19008356319,19510895879,19645113607,19658559421,19829662983,19851380157,19926877629,20090467805,20299444155,20295929279,20448980895,20446899615,20860216757,20985841047,21000736701,20983754655,21269172157,21399207389,21809393595,21799617973,21791352245,21807957431,21797537213,21998863805,22401516989,22879667645,22999139767,23282320829,23412536829,23403700223] else SparseCode.table 36 [23982781917,24611169543,24728619401,24728163513,24997064635,24993549759,25146590615,25144520095,25533935547,25533469881,25936578953,25927734457,25936123065,25920296445,26061952185,26070340793,26063078839,26188783551,26604086711,26758662537,26766562457,26758206649,26900780185,26892424377,26994089919,27575035175,27681477817,27680241149,28075742393,28084131001,28074505725,28082894333]) else (if i < 320 then SparseCode.table 36 [28215854517,28217112061,28210836927,28351120821,28344780215,28351329789,28336267199,28485289399,28483474943,28873297851,29022102967,29183005849,29174650041,29181621725,29173413373,29323150773,29308388759,29307450845,29301216671,29424862645,29425071613,29410009023,29584274909,29576066557,29709993367,29708015071,30364423647,30358181279,30917952919,31590491399,31590012057,32141771953] else SparseCode.table 36 [32379039675,32378750129,32378574009,32379766199,32371484085,32379700663,32371580413,32529536153,32526598111,32522501597,32662988213,32778035135,34005963961,34003154429,34140181689,34137372157,34286060981,34384453567,34556544439,34544254975,35059803575,35189759935,35382919135,35896534311,36302521521,36556547335,36556067993,36673717425,36673516729,36673541305,37509383605,38032495801])) else (if i < 416 then (if i < 384 then SparseCode.table 36 [38852658353,38939610559,38939850237,38939866559,39080119743,39088508351,39207316923,39618014623,39619063199,39619147229,39615010207,39619204511,39759596991,39919977879,39918955935,39910591935,40029197497,40146841019,40432053691,41636558269,41924777113,42066617781,42056005119,42169081791,42872689817,42864334009,42982024629,42973431191,42972550559,42974647711,42981078463,43100513717] else SparseCode.table 36 [43100341687,43100610045,43247109527,43242948023,43243216381,43400201623,43518858425,43922608059,43920463263,43918425565,43914247647,44742378903,45398109627,45817124025,45830882741,45932594613,45926426037,45931771327,46067860917,46065886645,46061520311,46065982973,46202029495,46771455413,46765286837,46756693399,46755755485,46753715615,46873167285,46871193013,46873376253,46871289341]) else (if i < 448 then SparseCode.table 36 [47032579549,47024371197,47030599133,47022284285,47158298007,47156319711,47292515735,47290529245,48081163743,48079115679,48215373277,48213333407,48768910743,48903128471,49709438137,49824085439,49953834423,49954092541,50791568569,51694745023,51703133631,51971294647,51971552765,52243150009,52778956285,52772681151,53028287933,53466564023,53585070473,54390697403,54407410873,54521460157] else SparseCode.table 36 [54818067609,55220798871,55217821087,55209571775,55326737847,55326995965,55460922775,55461033437,56419431901,56417342943,56413197727,56537835913,56786384317,57071596989,58819882427,58836456633,58950645181,59625188795])))) >>> (36*(i % 32))) % (1 <<< 36))
set_option maxHeartbeats 0 in
theorem b7_0 : range 7 v7 0 124 := base (a := 11) (b := 9) (len := 124) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_124 : range 7 v7 124 181 := base (a := 11) (b := 9) (len := 57) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_181 : range 7 v7 181 328 := base (a := 11) (b := 9) (len := 147) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b7_328 : range 7 v7 328 466 := base (a := 11) (b := 9) (len := 138) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h7 : range 7 v7 0 466 := (join (join b7_0 b7_124) (join b7_181 b7_328))
set_option maxHeartbeats 0 in
theorem b8_0 : range 8 v8 0 12 := SparseGuide.move 5 lib (SparseCode.table 60 [5629777804265536,504475729693609376,522418671388270594,292103969682429966,3838501460574656,183708877141914787,72168748096785921,334691786507429027,180145086923801602,111924787392033893,87890632348109923,520236126812867584,260125876580007968,111499277331630080,508146204850176]) (len := 12) h7 (sequence [11,0,9,12,1,14,20,2,20,4,16,6,10,13,24,15,26,38,3,46,7] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_12 : range 8 v8 12 24 := SparseGuide.move 5 lib (SparseCode.table 60 [74309637766225319,471857672099009984,73186792583564387,54046529511555074,111573392427530272,506655040871699552,116432785435001858,576463709388639399,1197369237471269,36456757629952,72060930258010273,1127002642841678,122836835646866945,2288120204860641,37190480479387747,504403604976122017,111573392428107521,506702239327325291,325397649850108960,51861764562783331,457853479469059,476582217159540782,3098878065999975,1134978700800]) (len := 12) h7 (sequence [40,54,1,50,1,30,42,56,46,1,66,5,32,44,60,50,72,76,52,62,1,74,76,17,80,13,82,98,1,108,9,100,112,3,84,102,108,124,3,86,104,116,3,88,106,118,128,132,130,90,120,134,130] 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_24 : range 8 v8 24 36 := SparseGuide.move 5 lib (SparseCode.table 60 [334462887198235943,77759662415447333,180179619537757216,14707067974746529,118328459011457041,334571803106161773,72523141690465379,2254034305324329,70368744177669,6087343049017357,468411754305619968,5500947313664,3483702835347461]) (len := 12) h7 (sequence [94,122,5,4,1,94,1,136,1,16,138,1,122,146,148,5,8,3,96,0,24,80,136,3,82,138,162,1,28,140,150,84,86,162,5,2,32,88,152,4,1,160,166,170] 68) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_36 : range 8 v8 36 48 := SparseGuide.move 5 lib (SparseCode.table 60 [36283918319616,1162218586570753,493695115722752,578079680098238880,39477312160333825,111583973012963425,16255214365507681,470626175490143264,1543943168]) (len := 12) h7 (sequence [34,142,154,8,10,90,156,94,1,164,168,170,92,144,158,96,12,98,1,14,40,100,1,102,104,176,44,106,146,16,160,1,108,162,178,180,1,18,110,182,20,50,1,112,178] 87) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_48 : range 8 v8 48 60 := SparseGuide.move 5 lib (SparseCode.table 60 [123181601297282464,14636887782634510,1126346617077773,478824155204039968,483025672589051904,426400]) (len := 12) h7 (sequence [116,176,114,118,180,148,122,164,182,120,124,178,126,128,132,166,180,134,168,182,130,170,172,174] 93) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_60 : range 8 v8 60 72 := SparseGuide.move 5 lib (SparseCode.table 60 [218497152929860995,126114259001542722,74312799092837485,85569495753754690,39832124794110350,1129201665081440,459047595705388,36101436794275904,445856469416478784,468585467546186796,37225512346615872,39477312160268368,111583973012963425,1129233908859297,471752508081963470,15814185026560]) (len := 12) h7 (sequence [35,192,186,206,9,188,194,208,218,7,210,212,224,198,214,220,192,232,1,216,228,234,240,1,190,202,236,238,242,3] 93) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_72 : range 8 v8 72 84 := SparseGuide.move 5 lib (SparseCode.table 60 [72065298579174503,3483322664649761,510068977135191040,41658881756103694,72058729016623137,108089723952596001,35219173278733,505529504849114125,506760525590331808,483026557365302304,2815196879918592,69189239809]) (len := 12) h7 (sequence [7,216,13,264,244,248,7,228,5,250,266,1,234,3,246,252,272,1,254,284,258,276,290,256,278,260,240,268,264,286,242,262,288,3,190] 124) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_84 : range 8 v8 84 96 := SparseGuide.move 5 lib (SparseCode.table 60 [72593164883565991,59408060450882,2251870748804097,2336476169764930,434705117301735424,114890241017448450,211108447551747,108547089046243426,15835379601377536,256040214745585856,37191016310119649,19632882948505665,2252901487940609,178121957509282,46240]) (len := 12) h7 (sequence [3,202,5,262,292,296,302,3,236,288,294,298,308,304,186,244,3,188,292,5,246,294,310,314,1,190,316,192,318,320,7,200,5,300,194,322,296,11] 148) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_96 : range 8 v8 96 108 := SparseGuide.move 5 lib (SparseCode.table 60 [3486654532683874,72275383447224416,73400310510393538,87890630265539587,576568575310007405,468460191875545089,96897777919000992,37192082485414304,36029932032294978,73183495052495904,15762600205747232,3449202337645568,111924169866805315,412114655570299915,483011611939244032]) (len := 12) h7 (sequence [324,298,338,3,326,340,196,328,200,1,344,348,3,198,332,202,346,350,354,204,334,1,356,206,248,11,208,250,302,7,252,360,3,254,372,210,216,364,374,380,1,212,258,366,382,214,260,384] 174) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_108 : range 8 v8 108 120 := SparseGuide.move 5 lib (SparseCode.table 60 [2322237344450562,182430971598014466,2251802397807616,74311606900635042,72057603768746050,2322240565739586,74311801254610016,37372471097166018,38363128959863809,38351344608772193,2322180816765955,72059861780862976,96]) (len := 12) h7 (sequence [304,262,376,264,378,218,266,5,318,378,388,1,320,220,392,268,222,270,5,312,1,370,272,310,360,394,1,274,362,396,224,276,228,364,366,402,3,226,280,368,398,312,404,230,282,400,370,406] 193) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_120 : range 8 v8 120 132 := SparseGuide.move 5 lib (SparseCode.table 60 [68721639424,74379837827121152,74351383666493446,2257311332564992,70369924874240,54078380370329664,459609819054080]) (len := 12) h7 (sequence [336,386,1,306,408,3,308,314,338,388,1,284,340,372,410,342,390,412,234,374,1,232,236,316,346,318,414,238,286,288,376,378,416,290,380,382,402,350,392,320,414,240,384,242,416] 204) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_132 : range 8 v8 132 144 := SparseGuide.move 5 lib (SparseCode.table 60 [85651959038709123,483504066459535554,74383129919357120,447087922637048896,468388668862628256,470811107400096,483521654754935884,37193214663330816,1162265398117408,14686603121364067,15131513395249165]) (len := 12) h7 (sequence [11,424,418,5,420,426,3,428,424,436,422,438,1,246,1,252,1,440,442,272,7,444,446,290] 209) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_144 : range 8 v8 144 156 := SparseGuide.move 5 lib (SparseCode.table 60 [222928630586540045,34373404674,36486207814828102,70437532928064,302165657592924546,2405181751712,78813062200760320,15069086125]) (len := 12) h7 (sequence [452,1,294,1,298,5,454,456,460,308,1,452,462,464,1,466,186,418,440,1,310,1,188,420,454,314,3,190,422,472,192,424,474,320,324,1] 227) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_156 : range 8 v8 156 168 := SparseGuide.move 5 lib (SparseCode.table 60 [1583310708932672,468833974320805952,108157928135000256,109248612462070893,6980813298532384,36100334062469133,3380999364150275,36710562956672,1161098709435405,110352501735176256,108547203567518784,37189985485491232,462]) (len := 12) h7 (sequence [194,456,338,5,196,476,348,198,478,350,1,200,458,480,484,1,202,482,204,486,206,442,1,360,7,208,460,1,210,490,380,212,444,492,382,214,1,216,462,496,498,500] 239) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_168 : range 8 v8 168 180 := SparseGuide.move 5 lib (SparseCode.table 60 [15094098209800256,70371968751616,37154699073683462,1196474809516032,37191015270975522,468375464014021729,72070788183951373,446676664320,104512]) (len := 12) h7 (sequence [218,426,388,474,220,428,392,468,488,1,450,222,430,394,1,470,224,446,490,492,402,226,432,448,494,504,470,1,228,502,496,506,3,434,230,450,508,232,436,478,474,414,234,464,498,1,236,438,472,482] 251) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_180 : range 8 v8 180 192 := SparseGuide.move 5 lib (SparseCode.table 60 [540446249371828224,2324369797822674,74394242004879938,555286565750904902,110340485664676326,114925425408346562,521291882857247756,72135178343094272,78149988137388096,222020205275191375,6]) (len := 12) h7 (sequence [238,452,512,240,500,242,466,512,1,422,514,3,438,418,3,420,514,3,422,524,424,526,426,3,526] 257) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_192 : range 8 v8 192 204 := SparseGuide.move 5 lib (SparseCode.table 60 [74311663962469391,648588752198893633,650840517061542339,6831266651441154,218426783171676162,14744522267361478,2282982735886,72144663762436096,72275510008285378,115475109665308672]) (len := 12) h7 (sequence [428,520,5,434,1,430,532,5,522,534,536,540,542,1,432,434,544,522,1,528,5,516,550,3,552,556,1,518,554,530,558,436,438,524,526] 266) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_204 : range 8 v8 204 216 := SparseGuide.move 5 lib (SparseCode.table 60 [37472456641054798,1584711173411873,334646713752396837,50926334785078565,37340695892100137,334718861679035433,397479055794929696,15023775237049353,25323160766049,36346937092374560,12845597669229603,10464100581671981,36065734846067712,471787280807233120,13472]) (len := 12) h7 (sequence [1,560,17,568,570,3,580,3,576,582,3,584,580,590,592,572,574,578,586,592,1] 281) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_216 : range 8 v8 216 228 := SparseGuide.move 5 lib (SparseCode.table 60 [337550070153249,469184702443454880,10133099195171360,14636709103809536,37156449325974563,1135126524960,325773246961452064,396719222924883051,550201753966]) (len := 12) h7 (sequence [17,598,1,612,3,564,600,3,606,614,3,608,612,624,626,602,610,620,626,566,604,616,622,576,606,3,608,628] 298) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_228 : range 8 v8 228 240 := SparseGuide.move 5 lib (SparseCode.table 60 [324273796477780275,937220869959188909,468841654124979213,73185074493227424,555105467313992704,38386633233399853,14407699555]) (len := 12) h7 (sequence [610,628,612,630,614,1,630,632,618,624,632,630,626,628,3,254,462,634,284,464,636,466,244,440,1] 316) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_240 : range 8 v8 240 252 := SparseGuide.move 5 lib (SparseCode.table 60 [38296548355258703,37190981885396032,37169094729927681,50665546273797281,400187151329230853,468902179441229249,72057610614965261,541593044946171918,485453076503726080,13]) (len := 12) h7 (sequence [638,248,442,5,496,7,250,634,1,498,3,642,1,636,254,654,1,256,646,258,444,648,660,260,500,262,656,264,658,266,658] 320) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_252 : range 8 v8 252 264 := SparseGuide.move 5 lib (SparseCode.table 60 [39406498920957967,109388212859895840,469609215917392330,37155797511177643,48417031509248001,72166549876673568,109283774252987757,2253071124005293,3378833662149632,446711202273]) (len := 12) h7 (sequence [268,640,1,274,502,1,270,3,652,638,642,1,664,274,644,668,1,276,446,648,672,3,278,646,280,448,650,676,506,282,666,670,652,508,450,678,1,284,654,3] 332) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_264 : range 8 v8 264 276 := SparseGuide.move 5 lib (SparseCode.table 60 [36028833527249921,36427935123545089,15094095674715585,540803661087899648,72108171588547782,70437532925954,79040008608089504,223463066247954630,2163910]) (len := 12) h7 (sequence [286,658,512,288,452,656,684,660,672,662,1,682,684,292,454,514,1,472,688,3,326,458,296,456,690,1,340,3,482,694,692] 343) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_276 : range 8 v8 276 288 := SparseGuide.move 5 lib (SparseCode.table 60 [70368778158560,540446250512745473,11894516856390689,2251870699591744,66]) (len := 12) h7 (sequence [696,458,300,302,460,634,372,1,656,636,462,700,304,306,516,410,1,688,694,696,518,698,702,464,700,684] 350) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_288 : range 8 v8 288 300 := SparseGuide.move 5 lib (SparseCode.table 60 [662112920708056480,117376179910281235,78816306017632360,222934787318553190,291899515475075073,238704259042115840,2625162699637350,221802728363393295,216460957346647234,525804052588530726,122837447645352192,117103554937757696,111974588424]) (len := 12) h7 (sequence [466,468,520,1,638,704,9,312,470,522,1,712,714,706,708,688,9,724,7,2,316,524,472,730,724,1,4,318,474,526,1,718,732] 352) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_300 : range 8 v8 300 312 := SparseGuide.move 5 lib (SparseCode.table 60 [21392098236957056,327964856037713153,21603622458791008,471970423654098189,115238720812356704,225641126745558210,111685305322538150,75505848266361961,77792959251384386,9834760259]) (len := 12) h7 (sequence [6,720,8,1,728,734,10,722,718,720,722,724,726,736,1,738] 370) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_312 : range 8 v8 312 324 := SparseGuide.move 5 lib (SparseCode.table 60 [3746221873216512,541030090127969731,507830352587273216,576918670442673600,183522200546967554,72099445278244899,612503946092611599,213877030950,1125899940429829,1440]) (len := 12) h7 (sequence [322,690,1,480,3,692,326,744,1,328,476,746,330,332,484,334,486,336,3,342,694,9,744,752,340,3,760,1,698,754,342,3,764,1,30,344,480,756,766,1] 372) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_324 : range 8 v8 324 336 := SparseGuide.move 5 lib (SparseCode.table 60 [285048404189184,106337239048,504473874332680192,576954468492381283,111959218332317697,577766053041572867,108195455416182208,36592021889187941,115059565943324685,219552031683218541,510208193334369]) (len := 12) h7 (sequence [32,346,478,482,758,772,760,1,778,34,768,774,764,36,770,776,746,1,756,5,758,788,760,784,762,786,788,766,1,784,790,352,782] 390) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_336 : range 8 v8 336 348 := SparseGuide.move 5 lib (SparseCode.table 60 [1099558813696,468832871553991074,109248677926666272,109317881675687968,1161393886758241,217299816999288832,494826406544416,397446000044704865,109227753919775019,310412084257,38315815875937280,37481562224231465]) (len := 12) h7 (sequence [72,354,484,778,790,784,74,356,486,786,76,1,788,780,358,488,640,1,362,1,642,5,644,794,362,5,802,1,364,490,496,796,798,804,1,366,492,648,800,806,368,494,650,808,802,812,370,652,810] 396) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_348 : range 8 v8 348 360 := SparseGuide.move 5 lib (SparseCode.table 60 [541593348802117632,37189933924876320,1099546428422,324308651227482112,8796395012096,36064497860977665,36318679696385,37472525580501024,1135256831008,3381113626398177,325397202448974881,36134388196474991,318912888880]) (len := 12) h7 (sequence [9,654,372,3,822,11,84,374,498,700,814,824,3,86,816,826,3,88,818,822,840,844,842,90,376,656,820,832,846,842,92,828,834,94,378,658,836,96,830,838,798,814,3,660,800,816,3] 407) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_360 : range 8 v8 360 372 := SparseGuide.move 5 lib (SparseCode.table 60 [36591756938576928,1099525292032,50665495841473965,34373370880,371056587139186688,5956364905054498,3]) (len := 12) h7 (sequence [818,848,820,852,848,822,850,854,824,1,850,826,1,854,856,858,128,384,500,840,856,850,130,842,848,132,844,858,854,134,846,852,386,528,1,390,718,1] 428) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_372 : range 8 v8 372 384 := SparseGuide.move 5 lib (SparseCode.table 60 [36028802387675136,108851657612455,327718565433082912,114953022946194531,475309293651987750,72693111827991853,74379831518763203,74351387963621446,387028179027968]) (len := 12) h7 (sequence [530,564,860,390,732,1,862,836,1,142,864,862,144,566,866,532,1,396,704,534,664,794,536,868,502,796,678] 432) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_384 : range 8 v8 384 396 := SparseGuide.move 5 lib (SparseCode.table 60 [111783303015597088,213624166556961,3694471852139584,72127969499325478,979815493474975840,324267970649171241,111781025314770178,35290672631081,334428866562262081,36318244537385,397830795827816801,388163039167529,115059500455568672,217301987199483910]) (len := 12) h7 (sequence [666,3,540,568,668,712,870,542,570,868,396,1,714,872,1,810,398,504,544,870,1,874,872,400,572,670,574,876,576,672,798,800,3,578,708,880,580,802,870,872,882,1] 435) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_396 : range 8 v8 396 408 := SparseGuide.move 5 lib (SparseCode.table 60 [223141717878285984,223151382458269702,6762202873927872,108851754994784,316659348833312,324368034787491873,56075093016617]) (len := 12) h7 (sequence [710,582,804,806,1,882,584,808,712,1,886,874,714,586,876,810,404,590,676,506,812,886,882,406,508,678,880,592,1,888,1,878,892,1] 443) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_408 : range 8 v8 408 420 := SparseGuide.move 5 lib (SparseCode.table 60 [74379762662901760,70368744177664,7043719555466240,1099679400000,36028797022208000,33]) (len := 12) h7 (sequence [408,550,1,412,552,752,896,554,754,860,5,556,598,896,410,1,728,900,1,830,558,600,702,412,1,734,902,1,838,152,898,908,900,154,904,902,156,602,910,158,604,906] 448) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_420 : range 8 v8 420 432 := SparseGuide.move 5 lib (SparseCode.table 60 [20442121258696704,468550305823490506,181305079037430880,180149486042159110,407188741607656454,223532988890087424,36487293374240966,1161084282175488,3244032]) (len := 12) h7 (sequence [606,814,816,5,608,758,818,898,718,1,914,610,722,820,912,914,612,724,760,822,900,916,1,726,762,764,862,902,1,614,824,826,916,768,904,728,616,828,906,830,730,772,908,732] 456) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_432 : range 8 v8 432 444 := SparseGuide.move 5 lib (SparseCode.table 60 [1133871366144,36283883717664,10133100269174784,108086394278117473,324260282648004192,36293547394057]) (len := 12) h7 (sequence [774,864,734,620,832,910,836,622,834,866,838,166,624,840,844,916,168,416,512,684,846,912,170,626,842,914,172,1,918,1,736,780,926,1,174,852,912,628,848,914,630,850,854,916] 462) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b8_444 : range 8 v8 444 451 := SparseGuide.move 5 lib (SparseCode.table 60 [39618912065860608,41763887356347427,472223972008657059,334402182103368096,13325]) (len := 7) h7 (sequence [1,918,920,632,856,858,924,930,926,742,928] 465) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h8 : range 8 v8 0 451 := (join (join (join (join (join b8_0 b8_12) (join b8_24 b8_36)) (join (join b8_48 b8_60) (join b8_72 (join b8_84 b8_96)))) (join (join (join b8_108 b8_120) (join b8_132 (join b8_144 b8_156))) (join (join b8_168 b8_180) (join b8_192 (join b8_204 b8_216))))) (join (join (join (join b8_228 b8_240) (join b8_252 b8_264)) (join (join b8_276 b8_288) (join b8_300 (join b8_312 b8_324)))) (join (join (join b8_336 b8_348) (join b8_360 (join b8_372 b8_384))) (join (join b8_396 b8_408) (join b8_420 (join b8_432 b8_444))))))
set_option maxHeartbeats 0 in
theorem b9_0 : range 9 v9 0 12 := SparseGuide.move 5 lib (SparseCode.table 60 [122832047901346913,1128170872995939,297276062007591362,122836581152227342,72092854653132001,253345106170479630,255622195281245287,73219812222830816,19633980244526094,253362698878763041,186019886272722023,182471719963923683,180184838996772129,180184672462083073,36104664568201248,113891813527554112,2325481090188301,2324404121960546,72166552428973475,37158098542462978,37401483666785280,1162219258643457,254022868120679,504406560953402402,74387474684576785,476328265038956544,2322176180194727,37193181712877742,111782228669793283,117764883844205,37190364850881539,5735445673590787,108262490084900965,471931285023067555,36064065210026403,36065080937513008,252308486472368165,96825756595301,110340461869139120,471754294417229858,72163264305400931,432380854906456130,537932226]) (len := 12) h8 (sequence [57,12,1,48,0,18,32,50,17,2,20,34,52,62,15,6,36,54,64,78,3,86,7,8,24,38,80,94,1,92,1,40,42,68,82,96,86,106,5,10,28,44,56,12,1,70,84,100,92,110,114,16,46,58,48,1,74,90,102,104,112,114,21] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_12 : range 9 v9 12 24 := SparseGuide.move 5 lib (SparseCode.table 60 [37191015202849831,476298991885320225,73219813297619168,1145072644097024,2251870755109317,3843247401109666,195979222440971431,110340495121581058,111466772986988610,49613331902772323,255016749810257090,506727526956009538,260121811359926274,74380898616967395,254471006077322304,506691277432031234,7889037919624194,36100300776440896,36081608521973792,74385328940588096,181277760911815909,73253868062917794,74382032488169538,1161154139326529,1196339552649282,2323342171341219,72130335753701378,36034363298676802,468424011068639234,3380379849427010,471857685017460834,79041726357965827,6832436124260418,186913890857289730,108194178664699078,39492339244270656,111584316576792673,3415151838506401,87890563805151280,222942489164644352,512]) (len := 12) h8 (sequence [15,136,17,138,1,164,120,142,166,9,122,1,168,11,124,144,170,17,126,146,5,186,1,218,128,148,178,202,11,130,150,172,1,180,190,204,220,13,152,174,182,192,206,222,230,244,3,154,194,208,246,132,156,136,210,212,234,250,256,3,134,160,138,184,198,214,224,186,252,258,260] 71) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_24 : range 9 v9 24 36 := SparseGuide.move 5 lib (SparseCode.table 60 [14636698856128513,74417148209397837,472178021979226178,3489921179385952,37193214307873219,39877537728398368,37238263064396195,54480835619949569,79024113670160846,74381964907381824,471870911383865346,78885976115511392,110901561743847490,108172221752608832,72166561767591021,111470757720162339,72621656860131360,108172189473212419,109215590686035053,3380999363833888,1690376755785729,74379769038681090,2322237346613312,36101434649935938,108298678472576064,14672309851784195,216172784261267520,506654959589196192,17627619963904,6769707050860610,2]) (len := 12) h8 (sequence [140,162,176,164,216,226,218,254,262,19,152,13,174,3,288,120,264,276,290,3,182,3,122,1,292,1,192,9,124,278,294,3,206,7,126,266,1,222,1,308,128,268,280,1,302,324,1,230,9,130,270,282,296,304,312,326,336,244,7,132,284,328,330,344,256,134,272,286,316,332,338,308,354,258,1] 132) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_36 : range 9 v9 36 48 := SparseGuide.move 5 lib (SparseCode.table 60 [109317927867518017,39515798323102752,109248612462068141,470626161544660480,79939340062628256,476720828170436674,72147839067790339,75522342176078405,471861015779281984,511231540041678944,180222135716163587,92402037015426274,77863187807016000,2746648834933825,38352135957547074,110339360245221440,2254067997881440,2322239492013218,180149551458484386,182402590790025389,223004116646037698,6972227850535334,110352933427677666,468831758098382286,2645782141138]) (len := 12) h8 (sequence [136,298,334,348,356,362,1,138,274,306,320,358,140,300,288,360,364,5,274,264,366,7,266,5,378,268,1,372,9,270,368,1,374,380,9,370,382,402,1,392,272,274,376,384,378,406,408] 182) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_48 : range 9 v9 48 60 := SparseGuide.move 5 lib (SparseCode.table 60 [44093729003517223,343721668255974441,37191153850783013,37155831905551411,36065116370797600,1584410315031553,36065734846067873,177022480417797,5631051124749472,118266804688702573,39406599933101165,252604378396000366,267321003288331873,5648198923203809,37545059023848625,108547468046742633,3483288304976896,14686624610790851,483338283327687713,37197595059159456,3843247974678579,41694614844060839,578044496982474928,51791398366000160,15097877445491744,522848683548510304]) (len := 12) h8 (sequence [21,412,17,420,436,7,414,438,3,458,1,424,442,452,460,3,426,444,454,462,458,466,468,416,446,456,468,450,5,154,298,1,142,276,3] 206) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_60 : range 9 v9 60 72 := SparseGuide.move 5 lib (SparseCode.table 60 [2288152452537423,1133604448089191,3483288304911393,510068977135191040,38295339323622414,72093913393922592,1162186409967681,1127034886586401,1127034886587457,1584410314935393,36556631320835493,6086944689751104,471787348898724909,52196054047752205,1724494868643855,87925814672720929,411062767591623715,37191084962578851,541573741673450595,579875849827811776,510595622148440078,1583743420662241,504452650280943696,2267405593083904]) (len := 12) h8 (sequence [144,278,470,7,334,9,146,5,498,148,280,1,478,482,7,348,7,150,282,472,484,500,3,356,3,480,486,510,1,474,154,488,502,524,1,156,284,492,514,526,532,3,158,490,516,160,286,494,536,362,162,476,504,498,528,364,164,288,496,530,538,166,290,366,3,306] 241) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_72 : range 9 v9 72 84 := SparseGuide.move 5 lib (SparseCode.table 60 [267086836271218914,2254522255842307,36105144359716002,86875377238070,74311662669137344,72059863997351936,72094979582919744,74394057756966912,79040008337500738,218637955970046018,233525487293497408,2271661929994447,36028797019389967,74590904295405037,494800646244448,288266703274773608,36032379058490465,540523216905437197,108092163782610176,125432321024204901,15844308321644611,108192050577837155,577974780293128449,223603356963176896,5735161199496291,1312286580931]) (len := 12) h8 (sequence [168,292,7,194,3,320,1,170,294,470,3,208,3,496,172,296,368,472,540,546,558,3,246,5,358,530,542,548,568,370,474,550,560,552,570,298,562,574,1,538,176,300,476,564,576,178,302,372,478,11,0,180,304,374,540,15,480,542,580,590,9,592,1,612,1] 272) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_84 : range 9 v9 84 96 := SparseGuide.move 5 lib (SparseCode.table 60 [108581824199917679,9720134935622755,577766055410401448,118290168208687215,9121551856182371,422497177870504,306280406347749588,37225102184627497,36282826195311618,36029931998708768,520341713766580323,2252901548294176,288266943511673925,471933480427586725,75509080224072736,111573045979645258,507782060680776739,18049597915040771,2427790433523951,186019886065103974,235318750457403619,37154803735889057,108581171358629984,39441684436716653,576567439325692961,81064912493151233,111584043847845888,291890001186294787,1689950454027520,252296205853262063,37189923279965421,37155985417077797,37191015171392513,37191016276591042,109213424869704737,1100620006413]) (len := 12) h8 (sequence [10,184,376,306,596,616,612,1,12,186,308,378,1,598,606,618,14,600,608,16,604,610,188,310,544,7,318,5,556,18,190,312,624,546,15,626,548,640,11,628,550,194,642,3,660,26,196,314,630,318,1,554,646,654,666,5,28,198,316,634,320,648,656,668,660,1,672,676,30,200,322,636,1,664,674,676,202,324,482,13] 310) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_96 : range 9 v9 96 108 := SparseGuide.move 5 lib (SparseCode.table 60 [1653735314949120,1131431859356712,37331719406654464,361417287821983776,1129201764765121,397478954691297315,269407848777123329,188033023336252448,41712178009473063,36032214941734945,471767524292234241,109212394155248739,36135450755236897,36032620647528481,108193150100636672,109213425943544832,484136960253756928,54078380974539168,2254033204520224,1591102008303015,42221281974846497,36063989411644448,46204956450202850,37199958667990049,182466153654853632,41843050216955906,1140302173996288,371058207588627493,108406523963935842,190462911688379397,218602702817532143,224165376124226979,217475927810146593,82190770509036709,14756658403193955,183839452271222888,101673]) (len := 12) h8 (sequence [32,204,326,484,558,19,486,684,696,9,488,560,208,698,5,724,40,210,328,334,562,688,702,716,726,3,42,212,330,492,690,704,718,728,3,44,214,332,494,706,720,730,724,732,736,734,46,216,564,496,708,722,738,734,48,218,498,712,50,220,336,380,412,500,5,598,1,712,1,742,1,606,1,382,414,502,618,752,56,224,338,384,750,752,1] 348) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_108 : range 9 v9 108 120 := SparseGuide.move 5 lib (SparseCode.table 60 [262583202282995951,41694624507737313,74380897584063777,72130232739495938,38282866758518816,3873579531796544,2276333716481,37444976889626688,118263479315472385,370422168905845760,507017865654798401,384284822240077824,397481256423565313,6828012305744289,42795397801838592,216526069279261706,37156002696530945,37154800039625766,36135485095095298,37193214506074145,396352055768253473,506654958347944301,11260109428893698,36310315054409729,1127447272620288,37189950085529601,36064015784379424,108122710375171104,72057662758486125,72059793329618944,281750030786568,83336556114378757,180888359838843360,14637836052463621,72057802412163232,5630771018598415,14742291639074849,7009593892837920]) (len := 12) h8 (sequence [58,226,416,504,340,386,506,578,682,7,232,3,350,1,522,228,342,388,418,508,756,11,584,3,694,420,510,758,580,684,770,7,390,422,512,760,762,232,582,686,772,774,7,790,1,234,344,424,514,348,766,688,690,786,796,5,236,346,394,428,518,350,692,778,780,584,1,798,800,790,1,804,808,238,352,430,520,768,522,588,782,784,694,1,788,802,806,808,240,398,638,740,5,248,60,242,400,434,566,816,13,602,3,714,436,568,590,640,696,742,822,11,402,438,524,818,246,592,642,698,824,5,846,1] 378) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_120 : range 9 v9 120 132 := SparseGuide.move 5 lib (SparseCode.table 60 [5629671332970501,175927234401440,70368744210433,468409992328806688,293862555745779717,288235873715096736,1586698366484739,101475,36115692797329409,36064015785394209,1583332212081696,34636833,372708057262621696,325773579714068590,54079513872673827,125151189860910112,23819991818250258,183525100488917157,5606275023917,219767120522019113,180149486042060992,108197545249970341,405334193854415877,186913890862078150,6973315920118982]) (len := 12) h8 (sequence [404,440,572,820,248,594,644,700,744,826,828,5,850,3,68,250,442,526,356,574,702,704,840,854,5,70,252,354,406,444,358,596,648,706,832,598,1,842,862,846,1,870,874,72,650,746,834,602,856,864,850,74,254,360,446,528,530,604,708,836,712,1,844,866,872,874,76,448,710,748,838,714,858,868,452,532,716,718,786,840,5,454,656,720,750,606,1,842,884,456,610,722,844,882,884,458,612,660,724,752,846,886,1,614,662,848,852] 430) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b9_132 : range 9 v9 132 140 := SparseGuide.move 5 lib (SparseCode.table 60 [181269919811534848,113719401733359718,111924791524622496,109426697244675491,468841653688336387,2199024336897,334392273439569193,457843514815501,21392545342816256,45]) (len := 8) h8 (sequence [460,726,728,854,1,886,462,616,668,730,618,1,892,110,260,466,536,362,732,736,870,892,886,112,262,364,576,538,738,872,882,114,468,734,874,884,116,1,876,888,894,1,620,678,754,898,878,1,118,880] 446) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h9 : range 9 v9 0 140 := (join (join (join b9_0 (join b9_12 b9_24)) (join b9_36 (join b9_48 b9_60))) (join (join b9_72 (join b9_84 b9_96)) (join b9_108 (join b9_120 b9_132))))
set_option maxHeartbeats 0 in
theorem b10_0 : range 10 v10 0 12 := SparseGuide.move 5 lib (SparseCode.table 60 [360334160483913953,256040222298482720,506656059973405933,38632991401377824,2322239499339841,38358698668001346,2287052940904514,3638528155130914,2324403081780231,74380313443631138,506657159319193603,74346882475822082,471861362518163520,1233655271165315,1129301724400002,542721155707320396,87892762717882594,74311629451527232,122831083644454977,74945152325623207,510051830636480577,37210807486946336,471794977355105313,7884852595563939,37191016277639207,577605825045988384,88982411972609025,2746648833884199,37190981916853287,469760962555020321,37192114714673575,3484353423246369,16260679074858432,72127964996929602,77757531037960418,113962298482329665,72098344754822383,124975990247176192,434671033543295011,111573046596272736,3381001591032931,288512993879395432,501653354690657,74590870144778753,122836581150162976,45317753651961057,18050182030819585,36031031475739887,471794976752174113,252447974126290147,37191016277869569,505530192078340129,36065115312784401,2276332707055,122836581305357376,294109642227817895,186060637553598720,180184838996772129,2330965793117185,360641199052226560,45317756866822465,14672333060177953]) (len := 12) h9 (sequence [49,22,17,40,9,50,37,24,52,17,72,7,26,54,78,116,11,42,3,74,1,140,0,28,56,80,118,142,15,2,30,58,1,144,11,4,32,60,120,146,17,6,34,62,82,96,122,7,170,1,206,36,64,84,98,124,1,160,190,11] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem b10_12 : range 10 v10 12 18 := SparseGuide.move 5 lib (SparseCode.table 60 [2276332701733,181556873714993216,41839717050746016,186054995316056224,36489669558444033,111994100492833793,36523931653392482,361424866390638691,111924892555815253,123954580453067875,180159395482600544,2251806329781313,1301998097072197,471928160167920645,224165311454360803,41700662283617281,1161087616582849,108581549314703363,48448915833455649,12504849999574121,37191016279736323,412114601819276320,77309525152,180255044530080194,111924889396614144,288691521592495523,577587760317333763,36028831386534913,37154732400183298,109473115771278368,37189929864893664,37155985417077797]) (len := 6) h9 (sequence [8,38,66,86,100,126,148,1,162,178,192,208,17,102,128,150,164,180,194,210,222,236,9,88,104,130,152,42,166,182,196,212,1,238,3,258,16,44,68,106,132,72,156,198,200,226,242,252,264,5,18,46,70,92,110,136,74,168,186,202,214,170,1,244,254,266,258,1,268,272,20,48,76,112,138,158,140,174,204,216,206,1,248,256,270,272] 116) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h10 : range 10 v10 0 18 := (join b10_0 b10_12)
set_option maxHeartbeats 0 in
theorem b11_0 : range 11 v11 0 1 := SparseGuide.move 5 lib (SparseCode.table 60 [74590870144780330,299637844121485312,180496939066130753,252315283137600737,45044828077039840,537937344]) (len := 1) h10 (sequence [35] 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem h11 : range 11 v11 0 1 := b11_0
theorem closed : RootGlue.obligation 4026 := Boost4026.finish (fun run => h11 0 (by decide) (by decide) (by decide +kernel) Boost4026.validity run)
end GuidedBoostIndex4026

namespace ZeroBase

def supply : List Nat := [4032,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def wideSupply : List Nat := [137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def extend (v : Nat) : Nat :=
  if v = 4032 then 137438957504 else if v = 16515072 then 274894422016 else if v = 1056964608 then 550812778496 else if v = 67645734912 then 1167157362688 else v

end ZeroBase


namespace ZeroDuplicate

open OneNotParam.Projection124760
open ZeroBase

def pairs : List (Nat × Nat) := [(29,0),(7,1),(21,2),(16,3),(0,4),(11,5)]

def lose (j : Nat) :=
  2199023255551 ^^^ (1090785345 <<< j)

def emptyPoint (r : Nat) : Nat :=
  if r = 0 ∨ r = 2 then 36 else if r = 1 then 37 else 35+r

def rows (j : Nat) := (List.range 41).map fun i =>
  if i < 36 ∧ i % 6 = j then emptyPoint (i/6) else i

def goal (b : Nat) := 14514288807 + (b <<< 36)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facts : ∀ p ∈ pairs,
    lose p.2 &&& 2199023255551 = lose p.2 ∧ goal p.1 &&& lose p.2 ≠ 0 ∧
    goal p.1 &&& lose p.2 ≠ lose p.2 ∧
    0 < (wideSupply.toFinset.filter (Cst (lose p.2))).card ∧
    pack (rows p.2) (lose p.2) = 2199023255551 ∧
    pack (rows p.2) (goal p.1 &&& lose p.2) = goal p.1 ∧
    ∀ a ∈ wideSupply.toFinset,
      pack (rows p.2) (a &&& lose p.2) = 0 ∨
      pack (rows p.2) (a &&& lose p.2) = 2199023255551 ∨
      pack (rows p.2) (a &&& lose p.2) ∈ wideSupply.toFinset := by
  decide +kernel

theorem close {b j k t : Nat} (pair : (b,j) ∈ pairs)
    (h : Min Z0 2199023255551 (goal b) k t wideSupply.toFinset) : False := by
  obtain ⟨hn,hz,ho,paid,mask,target,roots⟩ := facts (b,j) pair
  exact TwinRow.eliminate (rows j) hn hz ho paid mask target roots h

end ZeroDuplicate


namespace ZeroFirst

open OneNotParam.Projection124760

def residualOne (s : Finset Nat) (a : Nat) : Finset (Finset Nat) := {s, s.erase a}

def residualTwo (s : Finset Nat) (a b : Nat) : Finset (Finset Nat) :=
  (residualOne s a).biUnion (fun v => residualOne v b)

def unary (m : Nat) (s : Finset Nat) (a : Nat) : Finset (Bool × Finset Nat) :=
  let z := a ^^^ m
  if z = 0 ∨ z = m ∨ z ∈ s then ∅
  else (residualOne s a).image (fun v => (true, insert z v))

def binary (m : Nat) (s : Finset Nat) (a b : Nat) (d : Bool) : Finset (Bool × Finset Nat) :=
  let z := op d a b
  if a = b ∨ z = 0 ∨ z = m ∨ z ∈ s then ∅
  else (residualTwo s a b).image (fun v => (false, insert z v))

def children (m : Nat) (s : Finset Nat) : Finset (Bool × Finset Nat) :=
  s.biUnion (unary m s) ∪
    s.biUnion (fun a => s.biUnion (fun b => Finset.univ.biUnion (binary m s a b)))

private theorem oneMem (a : Nat) (u : Finset Nat) : u ∈ residualOne (insert a u) a := by
  by_cases h : a ∈ u <;> simp [residualOne, h]

private theorem twoMem (a b : Nat) (u : Finset Nat) : u ∈ residualTwo (insert a (insert b u)) a b :=
  Finset.mem_biUnion.mpr ⟨insert b u, oneMem a _, oneMem b _⟩

private theorem isFresh {z m : Nat} {s : Finset Nat} (h : z ∉ C m (s : Set Nat)) :
    ¬ (z = 0 ∨ z = m ∨ z ∈ s) := by
  rintro (hz | hz | hz)
  · exact h (Or.inr (Or.inl hz))
  · exact h (Or.inr (Or.inr hz))
  · exact h (Or.inl hz)

private theorem unaryMem {m a : Nat} {u : Finset Nat}
    (fresh : a ^^^ m ∉ C m (insert a u : Finset Nat)) :
    (true, insert (a ^^^ m) u) ∈ children m (insert a u) := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨a, by simp, ?_⟩
  simp only [unary, ite_eq_right (isFresh fresh)]
  exact Finset.mem_image.mpr ⟨u, oneMem a u, rfl⟩

private theorem binaryMem {m a b : Nat} {d : Bool} {u : Finset Nat} (ne : a ≠ b)
    (fresh : op d a b ∉ C m (insert a (insert b u) : Finset Nat)) :
    (false, insert (op d a b) u) ∈ children m (insert a (insert b u)) := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨a, by simp, Finset.mem_biUnion.mpr ⟨b, by simp, ?_⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨d, Finset.mem_univ _, ?_⟩
  have h := not_or.mpr ⟨ne, isFresh fresh⟩
  simp only [binary, ite_eq_right h]
  exact Finset.mem_image.mpr ⟨u, twoMem a b u, rfl⟩

theorem excludeChildren {m goal cap k t : Nat} {s : Finset Nat}
    (hg : goal ∉ s) (hk : k ≤ cap + 1) (ht : t ≤ 1)
    (reject : ∀ p ∈ children m s, ∀ l ≤ cap, ∀ v ≤ (if p.1 then 0 else 1),
      ¬ Min Z0 m goal l v p.2) (h : Min Z0 m goal k t s) : False := by
  rcases h with ⟨live, minimal⟩
  cases live with
  | stop => exact hg (by simp)
  | @un l v a u tail =>
    have step : Un m a (insert a u) (insert (a ^^^ m) u) := ⟨u,rfl,rfl⟩
    exact reject _ (unaryMem (step.fresh tail minimal)) l (by omega) v
      (by change v ≤ 0; omega) (step.min tail minimal)
  | @bi l v d a b u ne ok tail =>
    have step : Bi Z0 d a b (insert a (insert b u)) (insert (op d a b) u) := ⟨ne,u,rfl,rfl,ok⟩
    exact reject _ (binaryMem ne (step.fresh tail minimal)) l (by omega) _ ht (step.min tail minimal)

end ZeroFirst


namespace ZeroGate

open OneNotParam.Projection124760 OneNotParam.Table124760
open CounterCore ChainWide

theorem monotoneSol {q u m T : Nat} {S : Set Nat} (h : Sol Z0 m T q u S)
    (i j : Nat) (hn : u = 0) (ok : ∀ x ∈ S, ord i j x) : ord i j T := by
  induction h with
  | done ht => exact ok _ ht
  | un ha rest ih => omega
  | @bi q u s d a b ha hb hd rest ih =>
    apply ih hn
    rintro x (rfl | hx)
    · have pa := ok a ha
      have pb := ok b hb
      unfold ord at *
      cases d
      · simp only [op_bit, Bool.cond_false, Bool.and_eq_true]
        intro v
        exact ⟨pa v.1,pb v.2⟩
      · simp only [op_bit, Bool.cond_true, Bool.or_eq_true]
        intro v
        exact v.imp pa pb
    · exact ok _ hx

def area : Nat := 2043040759854
def tg : Nat := 2006288171046
def stock : List Nat := [2181562370, 4363124740, 8726249480, 34904997920, 274889965568, 550527565824, 1148903751680]
def vp : List (Nat × Nat) := [(39,25),(39,26),(36,3),(38,23),(5,23),(1,25),(1,31)]

def basis (x bits : Nat) : Finset Nat :=
  insert x (((stock.zipIdx.filter fun e => bits.testBit e.2).map Prod.fst).toFinset)

def Demand (p : Bool × Finset Nat) := ∀ k ≤ 9, ∀ t ≤ (if p.1 then 0 else 1),
  ¬ Min Z0 area tg k t p.2

abbrev Entry := {p : Bool × Finset Nat // Demand p}

def same (flag : Bool) (s : Finset Nat) (i j : Nat)
    (facts : area.testBit i = area.testBit j ∧ tg.testBit i ≠ tg.testBit j ∧
     ∀ x ∈ s, x.testBit i = x.testBit j) : Entry :=
  ⟨(flag,s), fun _ _ _ _ h => facts.2.1 (h.1.sol.agrees i j facts.1 facts.2.2)⟩

def ordered (s : Finset Nat) (i j : Nat) (facts : tg.testBit i = true ∧ tg.testBit j = false ∧
    ∀ x ∈ s, !x.testBit i || x.testBit j = true) : Entry := by
  refine ⟨(true,s), ?_⟩
  intro k hk t ht h
  have nz : t = 0 := Nat.eq_zero_of_le_zero ht
  have base : ∀ x ∈ s, ord i j x := by
    intro x hx hi
    simpa [hi] using facts.2.2 x hx
  have eq := monotoneSol h.1.sol i j nz base facts.1
  rw [facts.2.1] at eq
  contradiction

def Fits (s : Finset Nat) (n : Nat) (yes no : List Nat) (c : Machine) : Prop :=
  let rows := rectRows yes no
  n &&& area = n ∧ tg &&& n ≠ 0 ∧ tg &&& n ≠ n ∧
  9 ≤ c.cap + (s.filter (Cst n)).card ∧ rows.length = 648 ∧
  pack rows n = M2 ∧ pack rows (tg &&& n) = M60 ∧ c.bank.Nodup ∧
  ∀ x ∈ s, Available c.bank.toFinset (pack rows (x &&& n))

def quickFits (s : Finset Nat) (n : Nat) (yes no : List Nat) (c : Machine) : Prop :=
  n &&& area = n ∧ tg &&& n ≠ 0 ∧ tg &&& n ≠ n ∧
  9 ≤ c.cap + (s.filter (Cst n)).card ∧ 648 = 648 ∧
  FastRectangle.value yes no n = M2 ∧ FastRectangle.value yes no (tg &&& n) = M60 ∧ c.bank.Nodup ∧
  ∀ x ∈ s, Available c.bank.toFinset (FastRectangle.value yes no (x &&& n))

instance (s : Finset Nat) (n : Nat) (yes no : List Nat) (c : Machine) :
    Decidable (Fits s n yes no c) := by
  letI : Decidable (quickFits s n yes no c) := by unfold quickFits; infer_instance
  apply decidable_of_iff (quickFits s n yes no c)
  simp only [quickFits,Fits,FastRectangle.rowLen,FastRectangle.packed]

def chart (s : Finset Nat) (n : Nat) (yes no : List Nat) (c : Machine)
    (facts : Fits s n yes no c) : Entry := by
  refine ⟨(false,s), ?_⟩
  intro k hk t ht h
  obtain ⟨hn,h0,h1,save,len,hm,hg,nd,ins⟩ := facts
  exact localExcludesFast c.positives c.negatives (n := n) (cap := c.cap) (xs := c.bank)
    (rows := rectRows yes no) hk ht hn h0 h1 save len hm hg nd ins c.certified h

theorem finish {xs : List Entry}
    (cover : ZeroFirst.children area stock.toFinset ⊆ (xs.map Subtype.val).toFinset)
    {k t : Nat} (hk : k ≤ 10) (ht : t ≤ 1) (h : Min Z0 area tg k t stock.toFinset) : False := by
  apply ZeroFirst.excludeChildren (cap := 9) (by decide +kernel) hk ht _ h
  intro p hp
  obtain ⟨v,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (cover hp))
  exact eq ▸ v.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem project (reject : ∀ k ≤ 10, ∀ t ≤ 1, ¬ Min Z0 area tg k t stock.toFinset)
    {k t : Nat} (hk : k ≤ 13) (ht : t ≤ 1)
    (h : Min Z0 2199023255551 2144818067623 k t ZeroBase.wideSupply.toFinset) : False := by
  have fr := h.const (n := area) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨q,u,hq,hu,hs⟩ := fr
  have pay : (ZeroBase.wideSupply.toFinset.filter (Cst area)).card = 3 := by decide +kernel
  have run : Sol Z0 area tg q u (C area stock.toFinset) := by
    apply hs.mono le_rfl le_rfl
    rintro x (⟨a,ha,rfl⟩ | hv)
    · have members : ∀ a ∈ ZeroBase.wideSupply.toFinset,
          a &&& area = 0 ∨ a &&& area = area ∨ a &&& area ∈ stock.toFinset := by decide +kernel
      rcases members a ha with he | he | he
      · simp [C,he]
      · simp [C,he]
      · exact sub_C _ _ he
    · exact Or.inr hv
  apply rootCases (cap := 10) area tg stock vp (by omega) (by omega) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) run
  intro l hl q hq u hu hlive
  have one : ∀ l ∈ stock.sublists.filter (fun l => vp.all (fun p =>
      l.any (fun w => w.testBit p.1 != w.testBit p.2))), l = stock := by decide +kernel
  exact reject q hq u hu (one l hl ▸ hlive)

end ZeroGate


namespace ZeroDirect
open CounterCore OneNotParam.Table124760

def positive (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | a+1, x => (positive b a (x >>> 1) <<< b) ||| (if x.testBit 0 then (1 <<< b)-1 else 0)

def packed (a b x : Nat) : Nat :=
  let n := (1 <<< (a*b))-1
  let fill := M60 ^^^ n
  let hi := (x >>> a) * (n/((1 <<< b)-1))
  (positive b a x ||| (if x.testBit 0 then fill else 0)) |||
    ((hi ||| (if x.testBit a then fill else 0)) <<< 324)

def pool (a b : Nat) (xs : List Nat) := xs.map (packed a b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b1 : Machine := ⟨8,8,9,pool 8 8 [1106,3592,12336,32812,49344,10624],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Machine := ⟨6,6,8,pool 6 6 [546,780,1029,2184,3120],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : Machine := ⟨3,6,7,pool 3 6 [52,98,321,388],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : Machine := ⟨7,5,8,pool 7 5 [832,1548,2160,3074,168],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : Machine := ⟨6,6,8,pool 6 6 [416,780,2562,3120,1096],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : Machine := ⟨9,7,9,pool 9 7 [7176,10498,24624,33216,53252,680],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : Machine := ⟨6,6,8,pool 6 6 [162,408,1041,2308,3616],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : Machine := ⟨5,4,7,pool 5 4 [81,196,280,386],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : Machine := ⟨8,8,9,pool 8 8 [1560,5252,6240,18450,57472,33600],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n0 : Machine := ⟨4,2,4,pool 4 2 [40,20,26],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n1 : Machine := ⟨7,5,7,pool 7 5 [800,2316,3136,138,720],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n2 : Machine := ⟨11,5,7,pool 11 5 [4138,13568,16524,50688,10432,34864],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n3 : Machine := ⟨7,5,7,pool 7 5 [560,836,3136,3696,392,2210],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n4 : Machine := ⟨7,5,7,pool 7 5 [268,2848,3136,202,656],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n5 : Machine := ⟨7,5,7,pool 7 5 [536,864,888,3136,388,2194],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n6 : Machine := ⟨7,5,7,pool 7 5 [268,864,3136,3936,656,2186],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n7 : Machine := ⟨2,2,9,pool 2 2 [8,10,14],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n8 : Machine := ⟨7,4,7,pool 7 4 [800,1088,1354,140,720],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n9 : Machine := ⟨9,7,8,pool 9 7 [3360,5132,37056,57600,2704,53962],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n10 : Machine := ⟨9,6,8,pool 9 6 [2060,5152,6592,24832,656,24522],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n11 : Machine := ⟨6,5,7,pool 6 5 [784,1056,1700,200,1106],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n12 : Machine := ⟨12,8,9,pool 12 8 [9228,49200,101888,549248,919552,69952,368170],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n13 : Machine := ⟨9,7,8,pool 9 7 [5408,6336,18444,57600,7882,33424],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n14 : Machine := ⟨8,4,7,pool 8 4 [608,2572,3200,464,874],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n15 : Machine := ⟨7,5,7,pool 7 5 [800,2316,3136,720,3274],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n16 : Machine := ⟨5,5,7,pool 5 5 [200,784,114,676],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n17 : Machine := ⟨12,8,9,pool 12 8 [24960,51248,99840,271372,919552,103978,594240],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n18 : Machine := ⟨9,6,8,pool 9 6 [6272,21600,24832,25868,592,2826],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n19 : Machine := ⟨8,4,7,pool 8 4 [608,652,3200,874,2384],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n20 : Machine := ⟨6,5,7,pool 6 5 [304,392,1568,370,1220],FastStream.checked (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def n21 : Machine := ⟨10,8,9,pool 10 8 [6464,75818,156032,229888,5644,17456],FastStream.checked (by decide +kernel)⟩

end ZeroDirect


namespace ZeroDirectCover
open CounterCore ChainWide ZeroGate OneNotParam.Projection124760
open ZeroDirect
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  chart (basis 524288 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 524288 111) 5 23 (by decide +kernel),
  same false (basis 524288 126) 39 25 (by decide +kernel),
  same false (basis 524288 110) 5 23 (by decide +kernel),
  chart (basis 1048576 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 1048576 111) 5 23 (by decide +kernel),
  same false (basis 1048576 125) 39 26 (by decide +kernel),
  same false (basis 1048576 109) 5 23 (by decide +kernel),
  chart (basis 2097152 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 2097152 111) 5 23 (by decide +kernel),
  same false (basis 2097152 123) 36 3 (by decide +kernel),
  same false (basis 2097152 107) 5 23 (by decide +kernel),
  chart (basis 8388608 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 8388608 111) 2038669246506 [38,5,39,29,40,19,33] [35,25,31,21,27] n1 (by decide +kernel),
  same false (basis 8388608 119) 40 35 (by decide +kernel),
  same false (basis 8388608 103) 40 35 (by decide +kernel),
  chart (basis 33554432 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 33554432 95) 2 26 (by decide +kernel),
  same false (basis 33554432 126) 40 31 (by decide +kernel),
  same false (basis 33554432 94) 2 26 (by decide +kernel),
  chart (basis 67108864 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 67108864 95) 1 25 (by decide +kernel),
  chart (basis 67108864 125) 1492513194030 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  same false (basis 67108864 93) 1 25 (by decide +kernel),
  chart (basis 134217728 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 134217728 95) 1 25 (by decide +kernel),
  same false (basis 134217728 123) 36 3 (by decide +kernel),
  same false (basis 134217728 91) 1 25 (by decide +kernel),
  chart (basis 536870912 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 536870912 95) 1 25 (by decide +kernel),
  same false (basis 536870912 119) 38 23 (by decide +kernel),
  same false (basis 536870912 87) 1 25 (by decide +kernel),
  same false (basis 2147483648 63) 5 35 (by decide +kernel),
  chart (basis 2147483648 127) 1211180777512 [36,40,5,33] [35,3] n0 (by decide +kernel),
  same false (basis 2147483648 62) 5 35 (by decide +kernel),
  same false (basis 2147483648 126) 39 25 (by decide +kernel),
  same false (basis 4294967296 63) 1 31 (by decide +kernel),
  chart (basis 4294967296 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 4294967296 61) 1 31 (by decide +kernel),
  same false (basis 4294967296 125) 39 26 (by decide +kernel),
  chart (basis 6544687110 127) 1211180777512 [36,40,5,33] [35,3] n0 (by decide +kernel),
  same false (basis 8589934592 63) 1 31 (by decide +kernel),
  chart (basis 8589934592 127) 2034314510374 [36,2,38,20,40,32,1,19,39,5,29] [31,26,25,23,35] n2 (by decide +kernel),
  same false (basis 8589934592 59) 1 31 (by decide +kernel),
  same false (basis 8589934592 123) 36 3 (by decide +kernel),
  chart (basis 10907811850 127) 1488217178154 [36,38,40,5,1,19,33] [23,35,31,3,21] n3 (by decide +kernel),
  chart (basis 13089374220 127) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  same false (basis 34359738368 63) 1 31 (by decide +kernel),
  chart (basis 34359738368 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  same false (basis 34359738368 55) 1 31 (by decide +kernel),
  same false (basis 34359738368 119) 38 23 (by decide +kernel),
  chart (basis 37086560290 127) 1733254184974 [36,40,2,32,1,39,33] [31,26,25,3,27] n4 (by decide +kernel),
  chart (basis 39268122660 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 43631247400 127) 1733254184974 [36,40,2,32,1,39,33] [31,26,25,3,27] n4 (by decide +kernel),
  chart (basis 277071003650 127) 1211180777512 [36,40,5,33] [35,3] n0 (by decide +kernel),
  chart (basis 279252041732 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 283614117896 127) 1763788718122 [36,5,39,29,40,1,33] [35,25,31,3,27] n1 (by decide +kernel),
  chart (basis 309786574880 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 552675573762 127) 1211180777512 [36,40,5,33] [35,3] n0 (by decide +kernel),
  chart (basis 554823581700 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 559119597576 127) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  chart (basis 584895692832 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 825417531392 127) 1178968522762 [36,40,1,33] [31,3] n0 (by decide +kernel),
  chart (basis 1148937830402 127) 1488217178154 [36,38,5,1,19,40,33] [23,35,31,3,21] n5 (by decide +kernel),
  chart (basis 1148971909124 127) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  chart (basis 1149040066568 127) 1488217178154 [36,38,1,19,5,40,33] [23,31,35,3,21] n6 (by decide +kernel),
  chart (basis 1149449011232 127) 1733254184974 [36,40,2,32,1,39,33] [31,26,25,3,27] n4 (by decide +kernel),
  chart (basis 1423793717248 127) 1763788718122 [36,5,39,29,40,1,33] [35,25,31,3,27] n1 (by decide +kernel),
  chart (basis 1699431317504 127) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  same false (basis 1148937830402 63) 1 31 (by decide +kernel),
  chart (basis 1148971909124 63) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  same false (basis 1149040066568 63) 33 3 (by decide +kernel),
  same false (basis 1149449011232 63) 5 35 (by decide +kernel),
  chart (basis 1423793717248 63) 77311508488 [36,33] [3,21] n7 (by decide +kernel),
  chart (basis 1699431317504 63) 77443629064 [36,33] [3,27] n7 (by decide +kernel),
  same false (basis 552675573762 95) 1 25 (by decide +kernel),
  same false (basis 554823581700 95) 2 26 (by decide +kernel),
  chart (basis 559119597576 95) 1763788718122 [36,39,5,29,40,1,33] [35,25,31,27] n8 (by decide +kernel),
  chart (basis 584895692832 95) 1733254184974 [36,40,2,32,1,39,33] [31,26,25,3,27] n4 (by decide +kernel),
  chart (basis 825417531392 95) 2038677635114 [36,39,5,29,1,40,38,19,33] [25,35,31,23,3,27,21] n9 (by decide +kernel),
  chart (basis 1699431317504 95) 1768150794286 [36,39,5,29,2,1,40,32,33] [26,25,35,31,3,27] n10 (by decide +kernel),
  same false (basis 1699431317504 31) 29 35 (by decide +kernel),
  chart (basis 277071003650 111) 1488217178154 [36,40,38,5,33,19] [35,23,3,21,31] n11 (by decide +kernel),
  chart (basis 279252041732 111) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  chart (basis 283614117896 111) 1488217178154 [36,38,1,19,40,5,33] [31,23,35,21] n8 (by decide +kernel),
  same false (basis 309786574880 111) 5 23 (by decide +kernel),
  chart (basis 825417531392 111) 2038677635114 [36,38,1,19,5,40,39,29,33] [23,31,35,25,3,21,27] n9 (by decide +kernel),
  chart (basis 1423793717248 111) 2043040759854 [36,38,2,20,1,19,5,39,29,40,32,33] [23,26,25,31,35,3,21,27] n12 (by decide +kernel),
  same false (basis 1423793717248 47) 19 31 (by decide +kernel),
  same false (basis 825417531392 79) 19 25 (by decide +kernel),
  chart (basis 37086560290 119) 2038677635114 [36,5,39,29,38,40,1,19,33] [23,35,25,31,3,27,21] n13 (by decide +kernel),
  chart (basis 39268122660 119) 1765969756204 [36,5,39,29,40,2,32,33] [35,26,3,27] n14 (by decide +kernel),
  chart (basis 43631247400 119) 1763788718122 [36,5,39,29,40,1,33] [35,25,31,3,27] n15 (by decide +kernel),
  same false (basis 309786574880 119) 38 23 (by decide +kernel),
  chart (basis 584895692832 119) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  same false (basis 1149449011232 119) 40 35 (by decide +kernel),
  same false (basis 1149449011232 55) 5 35 (by decide +kernel),
  chart (basis 584895692832 87) 1763788718122 [36,40,39,1,33] [35,31,25,3,27] n16 (by decide +kernel),
  same false (basis 309786574880 103) 5 23 (by decide +kernel),
  chart (basis 10907811850 123) 68753031178 [36,1] [3,25] n7 (by decide +kernel),
  chart (basis 13089374220 123) 68786585612 [36,2] [3,26] n7 (by decide +kernel),
  chart (basis 43631247400 123) 68727865384 [36,5] [3,23] n7 (by decide +kernel),
  same false (basis 283614117896 123) 38 21 (by decide +kernel),
  same false (basis 559119597576 123) 39 27 (by decide +kernel),
  chart (basis 1149040066568 123) 79456894984 [36,33] [3,31] n7 (by decide +kernel),
  same false (basis 1149040066568 59) 33 3 (by decide +kernel),
  same false (basis 559119597576 91) 39 3 (by decide +kernel),
  same false (basis 283614117896 107) 38 3 (by decide +kernel),
  same false (basis 43631247400 115) 5 3 (by decide +kernel),
  chart (basis 6544687110 125) 2043040759854 [36,2,38,20,40,32,39,5,29,1,19,33] [26,23,35,31,25,3,21,27] n17 (by decide +kernel),
  chart (basis 13089374220 125) 1768150794286 [36,40,2,32,5,39,29,1,33] [35,26,31,25,3,27] n18 (by decide +kernel),
  chart (basis 39268122660 125) 1765969756204 [36,2,40,32,39,5,29,33] [26,35,3,27] n19 (by decide +kernel),
  chart (basis 279252041732 125) 1763788718122 [36,5,39,29,40,1,33] [35,25,31,3,27] n1 (by decide +kernel),
  same false (basis 554823581700 125) 39 26 (by decide +kernel),
  chart (basis 1148971909124 125) 1733254184974 [36,2,39,1,40,33] [26,25,31,3,27] n20 (by decide +kernel),
  chart (basis 1148971909124 61) 1733254184974 [36,40,39,1,33] [26,31,25,3,27] n16 (by decide +kernel),
  same false (basis 554823581700 93) 2 26 (by decide +kernel),
  chart (basis 279252041732 109) 2043040759854 [36,38,40,32,1,19,5,39,29,33] [31,23,35,26,25,3,21,27] n21 (by decide +kernel),
  same false (basis 39268122660 117) 20 23 (by decide +kernel),
  same false (basis 13089374220 121) 2 3 (by decide +kernel),
  chart (basis 6544687110 126) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n1 (by decide +kernel),
  chart (basis 10907811850 126) 1488217178154 [36,1,38,19,40,5,33] [31,23,35,3,21] n15 (by decide +kernel),
  chart (basis 37086560290 126) 2038677635114 [36,1,38,19,39,40,5,29,33] [25,31,23,35,3,21,27] n13 (by decide +kernel),
  chart (basis 277071003650 126) 1763788718122 [36,5,39,29,40,1,33] [35,25,31,3,27] n1 (by decide +kernel),
  same false (basis 552675573762 126) 39 25 (by decide +kernel),
  same false (basis 1148937830402 126) 40 31 (by decide +kernel),
  same false (basis 1148937830402 62) 1 31 (by decide +kernel),
  same false (basis 552675573762 94) 1 25 (by decide +kernel),
  chart (basis 277071003650 110) 1488217178154 [36,40,38,5,33] [31,35,23,3,21] n16 (by decide +kernel),
  same false (basis 37086560290 118) 19 23 (by decide +kernel),
  same false (basis 10907811850 122) 1 3 (by decide +kernel),
  same false (basis 6544687110 124) 32 31 (by decide +kernel),
  ordered (basis 894137008174 63) 1 25 (by decide +kernel),
  ordered (basis 894137008174 127) 1 25 (by decide +kernel),
  ordered (basis 1492513194030 127) 1 31 (by decide +kernel),
  ordered (basis 1768150794286 127) 1 25 (by decide +kernel),
  ordered (basis 2008135761934 127) 1 25 (by decide +kernel),
  ordered (basis 2034314510374 127) 1 25 (by decide +kernel),
  ordered (basis 2038677635114 127) 1 25 (by decide +kernel),
  ordered (basis 2040859197484 127) 1 25 (by decide +kernel),
  ordered (basis 1492513194030 95) 1 31 (by decide +kernel),
  ordered (basis 1768150794286 111) 1 25 (by decide +kernel),
  ordered (basis 2008135761934 119) 1 25 (by decide +kernel),
  ordered (basis 2034314510374 123) 1 25 (by decide +kernel),
  ordered (basis 2038677635114 125) 1 25 (by decide +kernel),
  ordered (basis 2040859197484 126) 1 3 (by decide +kernel)]
def pairs := entries.map Subtype.val
def Checks (a : Nat) : Prop :=
  (∀ p ∈ ZeroFirst.unary area stock.toFinset a, p ∈ pairs) ∧
  ∀ b ∈ stock.toFinset, ∀ d : Bool, ∀ p ∈ ZeroFirst.binary area stock.toFinset a b d, p ∈ pairs
instance (a : Nat) : Decidable (Checks a) := by unfold Checks; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch0 : Checks 2181562370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch1 : Checks 4363124740 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch2 : Checks 8726249480 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch3 : Checks 34904997920 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch4 : Checks 274889965568 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch5 : Checks 550527565824 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ch6 : Checks 1148903751680 := by decide +kernel
theorem fromStock (a : Nat) (ha : a ∈ stock.toFinset) : Checks a := by
  simp only [stock, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ch0
  · exact ch1
  · exact ch2
  · exact ch3
  · exact ch4
  · exact ch5
  · exact ch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover : ZeroFirst.children area stock.toFinset ⊆
    (entries.map Subtype.val).toFinset := by
  intro p hp
  apply List.mem_toFinset.mpr
  change p ∈ pairs
  rcases Finset.mem_union.mp hp with source | source
  · obtain ⟨a,ha,mem⟩ := Finset.mem_biUnion.mp source
    exact (fromStock a ha).1 p mem
  · obtain ⟨a,ha,rest⟩ := Finset.mem_biUnion.mp source
    obtain ⟨b,hb,rest⟩ := Finset.mem_biUnion.mp rest
    obtain ⟨d,_,mem⟩ := Finset.mem_biUnion.mp rest
    exact (fromStock a ha).2 b hb d p mem

theorem close {k t : Nat} (hk : k ≤ 13) (ht : t ≤ 1)
    (run : Min Z0 2199023255551 2144818067623 k t ZeroBase.wideSupply.toFinset) : False := by
  exact project (fun _ hq _ hu r => finish cover hq hu r) hk ht run


end ZeroDirectCover


namespace ZeroTiny
open CounterCore ZeroBase ZeroDirect
open OneNotParam.Projection124760
abbrev Entry := {b : Nat // Case 2199023255551 (14514288807 + 68719476736*b) wideSupply.toFinset}
def byChart (b n : Nat) (ys ns : List Nat) (m : Machine)
    (fit : Fits 2199023255551 (14514288807 + 68719476736*b) wideSupply.toFinset ⟨n,ys,ns,m⟩) : Entry :=
  ⟨b, fun _ hk _ ht run => chartRulesOut fit hk ht run⟩

theorem goal_eq (b : Nat) :
    ZeroDuplicate.goal b = 14514288807 + 68719476736 * b := by
  unfold ZeroDuplicate.goal
  rw [Nat.shiftLeft_eq]
  exact congrArg (14514288807 + ·) (Nat.mul_comm b (2^36))

def duplicate (b j : Nat) (pair : (b,j) ∈ ZeroDuplicate.pairs) : Entry :=
  ⟨b, fun _ _ _ _ run => ZeroDuplicate.close (b := b) (j := j) pair (by
    rw [goal_eq]
    exact run)⟩


def last : Entry := ⟨31, fun _ hk _ ht r => ZeroDirectCover.close hk ht r⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def entries : List Entry := [
  duplicate 0 4 (by decide),
  byChart 1 1592362009291 [36,0,1,7,18,19,30,33] [3,37,6,9,38,21,40,31] b1 (by decide +kernel),
  byChart 2 1317481218763 [0,1,30,33,37,7] [36,3,40,31,6,9] b2 (by decide +kernel),
  byChart 3 1030877348165 [36,37,2,20,0,18,24] [38,39,26,8,6] b5 (by decide +kernel),
  byChart 4 1486069170216 [5,38,33] [36,3,21,23,40,35] b4 (by decide +kernel),
  byChart 5 1900137155177 [36,0,5,11,24,29,30,33] [3,37,6,9,39,27,40,35] b1 (by decide +kernel),
  byChart 6 1486069170216 [5,38,33] [36,3,21,23,40,35] b4 (by decide +kernel),
  duplicate 7 1 (by decide),
  byChart 8 1728892108810 [1,39,33] [36,3,27,25,40,31] b4 (by decide +kernel),
  byChart 9 1861968986502 [36,39,1,7,2,32] [37,40,31,25,8,26] b6 (by decide +kernel),
  byChart 10 1728892108810 [1,39,33] [36,3,27,25,40,31] b4 (by decide +kernel),
  duplicate 11 5 (by decide),
  byChart 12 1486069170216 [5,38,33] [36,3,21,23,40,35] b4 (by decide +kernel),
  byChart 13 1861968986502 [36,39,1,7,2,32] [37,40,31,25,8,26] b6 (by decide +kernel),
  byChart 14 1486069170216 [5,38,33] [36,3,21,23,40,35] b4 (by decide +kernel),
  byChart 15 1869602620237 [36,39,37,33,2,32,0,30,24] [40,3,27,9,26,8,6] b7 (by decide +kernel),
  duplicate 16 3 (by decide),
  byChart 17 2029951385634 [36,40,1,19,5,29] [38,39,25,31,23,35] b6 (by decide +kernel),
  byChart 18 756031685063 [1,0,2,37,7,24] [36,6,8,39,25,26] b8 (by decide +kernel),
  byChart 19 2029951385634 [36,40,1,19,5,29] [38,39,25,31,23,35] b6 (by decide +kernel),
  byChart 20 1479625146402 [1,5,40,38,19] [36,31,35,23] b9 (by decide +kernel),
  duplicate 21 2 (by decide),
  byChart 22 1479625146402 [1,5,40,38,19] [36,31,35,23] b9 (by decide +kernel),
  byChart 23 2038677635114 [36,1,5,38,19,40,33,29] [3,21,23,31,35,39,25,27] b10 (by decide +kernel),
  byChart 24 1724530032646 [2,1,39,40,32] [36,26,25,31] b9 (by decide +kernel),
  byChart 25 1030894387590 [36,39,2,20,1,19,7] [38,37,8,26,25] b5 (by decide +kernel),
  byChart 26 755998130501 [0,2,37,39,24] [36,6,8,26] b9 (by decide +kernel),
  byChart 27 2038677635114 [36,5,1,39,29,40,33,19] [3,27,25,35,31,38,23,21] b10 (by decide +kernel),
  byChart 28 1479625146402 [1,5,40,38,19] [36,31,35,23] b9 (by decide +kernel),
  duplicate 29 0 (by decide),
  byChart 30 755998130501 [0,2,37,39,24] [36,6,8,26] b9 (by decide +kernel),
  last]

theorem numbers : ∀ b : Fin 32, b.val ∈ entries.map Subtype.val := by decide +kernel

theorem cases (b : Fin 32) : Case 2199023255551 (14514288807 + 68719476736*b.val) wideSupply.toFinset := by
  obtain ⟨v,_,e⟩ := List.mem_map.mp (numbers b)
  exact e ▸ v.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem done : RootGlue.obligation 4090 :=
  extendCases 4090 32 2199023255551 wideSupply.toFinset extend (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cases

end ZeroTiny

namespace ZeroFast

open OneNotParam.Projection124760

theorem close (k : Nat) (hk : k ≤ 13) (t : Nat) (ht : t ≤ 1)
    (h : Min Z0 68719476735 14514288807 k t ZeroBase.supply.toFinset) : False :=
  ZeroTiny.done k hk t ht h

end ZeroFast

namespace Witness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [6,8]⟩, ⟨.or, [9,10]⟩, ⟨.or, [13,5]⟩, ⟨.and, [1,12]⟩,
    ⟨.and, [3,11]⟩, ⟨.or, [7,8]⟩, ⟨.and, [4,17]⟩, ⟨.or, [14,15]⟩,
    ⟨.or, [19,16]⟩, ⟨.or, [20,18]⟩, ⟨.not, [21]⟩, ⟨.or, [12,9]⟩,
    ⟨.and, [5,23]⟩, ⟨.or, [22,24]⟩], 25⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem readsBack : NestedCover.ReadsBack 12 circuit := by
  have h : ∀ j : Fin circuit.gates.length, ∀ i ∈ (NestedCover.gateAt circuit j.val).inputs,
      i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tableFourteen : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C = 1 ∧ C.size = 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 14514288807 (6 * i.val + j.val)) C := by
  exact ⟨circuit, fanIn, readsBack, by decide, by decide, by decide +kernel⟩

end Witness

namespace Resolution

open RootGlue

theorem all : ∀ s ∈ supports, obligation s := by
  apply LeadCases.allClosed
  intro s hs
  simp only [LeadCases.todo,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FastIndexP2042.closed
  · exact GateFirstIndex3066.closed
  · exact Closed3071.close
  · exact Dense3578.closed
  · exact FastIndexP3834.closed
  · exact FastIndexP3962.closed
  · exact GuidedBoostIndex4026.closed
  · exact ZeroFast.close

end Resolution

end PEqualNP.Outside.V_meta_124919__k14_aux

theorem PEqualNP.Outside.V_meta_124919__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  constructor
  · obtain ⟨C,hf,hr,hn,hs,rep⟩ := PEqualNP.Outside.V_meta_124919__k14_aux.Witness.tableFourteen
    exact ⟨C,hf,hr,hn.le,hs.le,rep⟩
  · intro C hf _ hn rep
    exact PEqualNP.Outside.V_meta_124919__k14_aux.RootGlue.lower PEqualNP.Outside.V_meta_124919__k14_aux.Resolution.all C hf hn rep
