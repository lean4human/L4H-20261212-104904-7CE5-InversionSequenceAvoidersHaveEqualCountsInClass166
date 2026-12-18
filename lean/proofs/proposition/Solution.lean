import Mathlib
import Target

/-!
  Proof of 7CE5 (InversionSequenceAvoidersHaveEqualCountsInClass166):
  |I_{n+1}(010, 100, 110, 201)| = |I_{n+1}(010, 101, 120, 201)|.
-/

-- ============================================================================
-- Part 1: Abstract 2-parameter generating trees
-- ============================================================================

def GenLayer (Child : ℕ → ℕ → Type) (next : ∀ k l, Child k l → ℕ × ℕ) (n : ℕ) :
    Σ (α : Type), α → ℕ × ℕ :=
  Nat.recOn n
    ⟨PUnit.{1}, fun _ => (1, 0)⟩
    (fun _ p => ⟨Σ x : p.1, Child (p.2 x).1 (p.2 x).2,
      fun ⟨x, c⟩ => next (p.2 x).1 (p.2 x).2 c⟩)

lemma next_cast {Child : ℕ → ℕ → Type} {next : ∀ k l, Child k l → ℕ × ℕ}
    {p q : ℕ × ℕ} (h : p = q) (c : Child q.1 q.2) :
    next p.1 p.2 (Equiv.cast (by rw [h]) c) = next q.1 q.2 c := by
  subst h; rfl

def equivOfGenTree
    (Child : ℕ → ℕ → Type) (next : ∀ k l, Child k l → ℕ × ℕ)
    (S : ℕ → Type) (lbl : ∀ n, S n → ℕ × ℕ)
    (base : S 0 ≃ PUnit.{1})
    (base_lbl : ∀ x : S 0, lbl 0 x = (1, 0))
    (step : ∀ n, S (n + 1) ≃ Σ x : S n, Child (lbl n x).1 (lbl n x).2)
    (step_lbl : ∀ n (x : S n) (c : Child (lbl n x).1 (lbl n x).2),
      lbl (n + 1) ((step n).symm ⟨x, c⟩) = next (lbl n x).1 (lbl n x).2 c) :
    ∀ n, Σ' (e : S n ≃ (GenLayer Child next n).1),
      ∀ x : S n, (GenLayer Child next n).2 (e x) = lbl n x
  | 0 => ⟨base, fun x => (base_lbl x).symm⟩
  | n + 1 =>
    let ih := equivOfGenTree Child next S lbl base base_lbl step step_lbl n
    let e_n := ih.1
    let h_n := ih.2
    let e_sig : (Σ x : S n, Child (lbl n x).1 (lbl n x).2) ≃
        (Σ y : (GenLayer Child next n).1,
          Child ((GenLayer Child next n).2 y).1 ((GenLayer Child next n).2 y).2) :=
      Equiv.sigmaCongr e_n (fun x => Equiv.cast (by rw [h_n x]))
    let e_next : S (n + 1) ≃ (GenLayer Child next (n + 1)).1 :=
      (step n).trans e_sig
    ⟨e_next, fun z => by
      have hz : z = (step n).symm (step n z) := ((step n).symm_apply_apply z).symm
      rcases hst : step n z with ⟨x, c⟩
      have hz' : z = (step n).symm ⟨x, c⟩ := by rw [← hst]; exact hz
      rw [hz']
      have h1 : e_next ((step n).symm ⟨x, c⟩) = e_sig ⟨x, c⟩ :=
        congrArg e_sig ((step n).apply_symm_apply ⟨x, c⟩)
      rw [h1, step_lbl n x c]
      exact next_cast (h_n x) c⟩

def T1Child (k l : ℕ) : Type := Fin k ⊕ Fin (l + 1)

def t1Next (k _l : ℕ) : T1Child k _l → ℕ × ℕ
  | Sum.inl j => (k - j.val, j.val)
  | Sum.inr i => (k + 1, i.val)

def T2Child (k l : ℕ) : Type := Unit ⊕ Fin k ⊕ Fin l

def t2Next (k l : ℕ) : T2Child k l → ℕ × ℕ
  | Sum.inl () => (k + 1, 0)
  | Sum.inr (Sum.inl j) => (j.val + 1, k + l - (j.val + 1))
  | Sum.inr (Sum.inr i) => (k + 1, i.val)

abbrev T1Layer := GenLayer T1Child t1Next
abbrev T2Layer := GenLayer T2Child t2Next

-- ============================================================================
-- Part 2: List Bool helpers for shuffle words
-- ============================================================================

def leadF : List Bool → ℕ
  | [] => 0
  | false :: ws => leadF ws + 1
  | true :: _ => 0

def insLeadT : List Bool → ℕ → List Bool
  | ws, 0 => true :: ws
  | false :: ws, i + 1 => false :: insLeadT ws i
  | ws, _ + 1 => true :: ws

def delLeadT : List Bool → List Bool
  | [] => []
  | true :: ws => ws
  | false :: ws => false :: delLeadT ws

lemma leadF_le_length (ws : List Bool) : leadF ws ≤ ws.length := by
  induction ws with
  | nil => simp [leadF]
  | cons b ws ih => cases b <;> simp [leadF]; omega

lemma leadF_eq_length_of_count_true_zero (ws : List Bool) (h : ws.count true = 0) :
    leadF ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    cases b with
    | true => simp at h
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simp [leadF, ih h]

lemma leadF_insLeadT (ws : List Bool) (i : ℕ) (hi : i ≤ leadF ws) :
    leadF (insLeadT ws i) = i := by
  induction ws generalizing i with
  | nil => simp [leadF] at hi; subst hi; simp [insLeadT, leadF]
  | cons b ws ih =>
    cases b with
    | true => simp [leadF] at hi; subst hi; simp [insLeadT, leadF]
    | false =>
      cases i with
      | zero => simp [insLeadT, leadF]
      | succ i => simp [leadF] at hi; simp [insLeadT, leadF, ih i hi]

lemma delLeadT_insLeadT (ws : List Bool) (i : ℕ) (hi : i ≤ leadF ws) :
    delLeadT (insLeadT ws i) = ws := by
  induction ws generalizing i with
  | nil => simp [leadF] at hi; subst hi; simp [insLeadT, delLeadT]
  | cons b ws ih =>
    cases b with
    | true => simp [leadF] at hi; subst hi; simp [insLeadT, delLeadT]
    | false =>
      cases i with
      | zero => simp [insLeadT, delLeadT]
      | succ i => simp [leadF] at hi; simp [insLeadT, delLeadT, ih i hi]

lemma insLeadT_delLeadT (ws : List Bool) (h : 0 < ws.count true) :
    insLeadT (delLeadT ws) (leadF ws) = ws := by
  induction ws with
  | nil => simp at h
  | cons b ws ih =>
    cases b with
    | true => simp [leadF, delLeadT, insLeadT]
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simp [leadF, delLeadT, insLeadT, ih h]

lemma leadF_le_leadF_delLeadT (ws : List Bool) (h : 0 < ws.count true) :
    leadF ws ≤ leadF (delLeadT ws) := by
  induction ws with
  | nil => simp at h
  | cons b ws ih =>
    cases b with
    | true => simp [leadF, delLeadT]
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simp [leadF, delLeadT]
      exact ih h

lemma count_false_insLeadT (ws : List Bool) (i : ℕ) (hi : i ≤ leadF ws) :
    (insLeadT ws i).count false = ws.count false := by
  induction ws generalizing i with
  | nil => simp [leadF] at hi; subst hi; simp [insLeadT]
  | cons b ws ih =>
    cases b with
    | true => simp [leadF] at hi; subst hi; simp [insLeadT]
    | false =>
      cases i with
      | zero => simp [insLeadT]
      | succ i => simp [leadF] at hi; simp [insLeadT, ih i hi]

lemma count_true_insLeadT (ws : List Bool) (i : ℕ) (hi : i ≤ leadF ws) :
    (insLeadT ws i).count true = ws.count true + 1 := by
  induction ws generalizing i with
  | nil => simp [leadF] at hi; subst hi; simp [insLeadT]
  | cons b ws ih =>
    cases b with
    | true => simp [leadF] at hi; subst hi; simp [insLeadT]
    | false =>
      cases i with
      | zero => simp [insLeadT]
      | succ i => simp [leadF] at hi; simp [insLeadT, ih i hi]

lemma count_false_delLeadT (ws : List Bool) (h : 0 < ws.count true) :
    (delLeadT ws).count false = ws.count false := by
  induction ws with
  | nil => simp at h
  | cons b ws ih =>
    cases b with
    | true => simp [delLeadT]
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simp [delLeadT, ih h]

lemma count_true_delLeadT (ws : List Bool) (h : 0 < ws.count true) :
    (delLeadT ws).count true = ws.count true - 1 := by
  induction ws with
  | nil => simp at h
  | cons b ws ih =>
    cases b with
    | true => simp [delLeadT]
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simp [delLeadT, ih h]

def trailF (w : List Bool) : ℕ := leadF w.reverse
def insTrailT (w : List Bool) (i : ℕ) : List Bool := (insLeadT w.reverse i).reverse
def delTrailT (w : List Bool) : List Bool := (delLeadT w.reverse).reverse

lemma trailF_eq_length_of_count_true_zero (w : List Bool) (h : w.count true = 0) :
    trailF w = w.length := by
  rw [trailF, leadF_eq_length_of_count_true_zero w.reverse (by simpa using h), List.length_reverse]

lemma trailF_insTrailT (w : List Bool) (i : ℕ) (hi : i ≤ trailF w) :
    trailF (insTrailT w i) = i := by
  simp [trailF, insTrailT, leadF_insLeadT w.reverse i hi]

lemma delTrailT_insTrailT (w : List Bool) (i : ℕ) (hi : i ≤ trailF w) :
    delTrailT (insTrailT w i) = w := by
  simp [delTrailT, insTrailT, delLeadT_insLeadT w.reverse i hi]

lemma insTrailT_delTrailT (w : List Bool) (h : 0 < w.count true) :
    insTrailT (delTrailT w) (trailF w) = w := by
  simp [insTrailT, delTrailT, trailF, insLeadT_delLeadT w.reverse (by simpa using h)]

lemma trailF_le_trailF_delTrailT (w : List Bool) (h : 0 < w.count true) :
    trailF w ≤ trailF (delTrailT w) := by
  simpa [trailF, delTrailT] using leadF_le_leadF_delLeadT w.reverse (by simpa using h)

lemma count_false_insTrailT (w : List Bool) (i : ℕ) (hi : i ≤ trailF w) :
    (insTrailT w i).count false = w.count false := by
  simpa [insTrailT] using count_false_insLeadT w.reverse i hi

lemma count_true_insTrailT (w : List Bool) (i : ℕ) (hi : i ≤ trailF w) :
    (insTrailT w i).count true = w.count true + 1 := by
  simpa [insTrailT] using count_true_insLeadT w.reverse i hi

lemma count_false_delTrailT (w : List Bool) (h : 0 < w.count true) :
    (delTrailT w).count false = w.count false := by
  simpa [delTrailT] using count_false_delLeadT w.reverse (by simpa using h)

lemma count_true_delTrailT (w : List Bool) (h : 0 < w.count true) :
    (delTrailT w).count true = w.count true - 1 := by
  simpa [delTrailT] using count_true_delLeadT w.reverse (by simpa using h)

lemma eq_replicate_false_of_count_true_zero (w : List Bool) (h : w.count true = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    cases b with
    | true => simp at h
    | false =>
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih h)

lemma length_eq_count_false_of_count_true_zero (w : List Bool) (h : w.count true = 0) :
    w.length = w.count false := by
  have hw := eq_replicate_false_of_count_true_zero w h
  conv_rhs => rw [hw]
  simp

-- ============================================================================
-- Part 3: Inductive type Rect
-- ============================================================================

inductive Rect : Type
  | leaf : Rect
  | cap : Rect → Rect
  | snocLeaf : Rect → List Bool → Rect
  | snocCap : Rect → List Bool → Rect → Rect
  deriving DecidableEq

def rectSize : Rect → ℕ
  | Rect.leaf => 1
  | Rect.cap R => rectSize R + 1
  | Rect.snocLeaf R _ => rectSize R + 1
  | Rect.snocCap R _ R2 => rectSize R + (rectSize R2 + 1)

lemma rectSize_pos (R : Rect) : 0 < rectSize R := by
  cases R <;> simp [rectSize]

lemma rectSize_eq_one_iff (R : Rect) : rectSize R = 1 ↔ R = Rect.leaf := by
  cases R with
  | leaf => simp [rectSize]
  | cap R => have := rectSize_pos R; simp [rectSize]; omega
  | snocLeaf R _ => have := rectSize_pos R; simp [rectSize]; omega
  | snocCap R _ R2 => have := rectSize_pos R; have := rectSize_pos R2; simp [rectSize]; omega

def rectLeftH : Rect → ℕ
  | Rect.leaf => 1
  | Rect.cap R => rectLeftH R + 1
  | Rect.snocLeaf R _ => rectLeftH R
  | Rect.snocCap R _ _ => rectLeftH R

lemma rectLeftH_pos (R : Rect) : 0 < rectLeftH R := by
  induction R with
  | leaf => simp [rectLeftH]
  | cap _ _ => simp [rectLeftH]
  | snocLeaf _ _ ih => simpa [rectLeftH] using ih
  | snocCap _ _ _ ih _ => simpa [rectLeftH] using ih

def rectRightH : Rect → ℕ
  | Rect.leaf => 1
  | Rect.cap R => rectRightH R + 1
  | Rect.snocLeaf _ _ => 1
  | Rect.snocCap _ _ R2 => rectRightH R2 + 1

lemma rectRightH_pos (R : Rect) : 0 < rectRightH R := by
  cases R <;> simp [rectRightH]

def rectValid : Rect → Prop
  | Rect.leaf => True
  | Rect.cap R => rectValid R
  | Rect.snocLeaf R w =>
    rectValid R ∧ w.count false = rectRightH R - 1 ∧ w.count true = 0
  | Rect.snocCap R w R2 =>
    rectValid R ∧ rectValid R2 ∧ w.count false = rectRightH R - 1 ∧ w.count true = rectLeftH R2

def rectTouchesW : Rect → Bool
  | Rect.leaf => true
  | Rect.cap R => rectTouchesW R
  | Rect.snocLeaf _ _ => false
  | Rect.snocCap _ _ _ => false

def rectLNE : Rect → ℕ
  | Rect.leaf => 0
  | Rect.cap R => rectLNE R
  | Rect.snocLeaf _ w => w.length
  | Rect.snocCap _ w R2 => if rectTouchesW R2 then trailF w else rectLNE R2

lemma rectLNE_eq_zero_of_touchesW (R : Rect) (h : rectTouchesW R = true) :
    rectLNE R = 0 := by
  induction R with
  | leaf => rfl
  | cap R ih => exact ih h
  | snocLeaf _ _ => simp [rectTouchesW] at h
  | snocCap _ _ _ => simp [rectTouchesW] at h

def rectNumBlocks : Rect → ℕ
  | Rect.leaf => 1
  | Rect.cap _ => 1
  | Rect.snocLeaf R _ => rectNumBlocks R + 1
  | Rect.snocCap R _ _ => rectNumBlocks R + 1

lemma rectNumBlocks_pos (R : Rect) : 0 < rectNumBlocks R := by
  cases R <;> simp [rectNumBlocks]

def rectLT2 : Rect → ℕ
  | Rect.leaf => 0
  | Rect.cap R => (rectNumBlocks R - 1) + rectLT2 R
  | Rect.snocLeaf _ _ => 0
  | Rect.snocCap _ _ R2 => (rectNumBlocks R2 - 1) + rectLT2 R2

abbrev RectSet (n : ℕ) : Type := { R : Rect // rectValid R ∧ rectSize R = n + 1 }

-- ============================================================================
-- Part 4: RectSet n ≃ (T1Layer n).1
-- ============================================================================

def ins1Star1 : Rect → ℕ → Rect
  | Rect.leaf, _ => Rect.snocLeaf Rect.leaf []
  | Rect.cap R, j =>
    if j + 1 = rectRightH R + 1 then Rect.snocLeaf (Rect.cap R) (List.replicate (rectRightH R) false)
    else Rect.cap (ins1Star1 R j)
  | Rect.snocLeaf R w, _ => Rect.snocLeaf (Rect.snocLeaf R w) []
  | Rect.snocCap R w R2, j =>
    if j + 1 = rectRightH R2 + 1 then
      Rect.snocLeaf (Rect.snocCap R w R2) (List.replicate (rectRightH R2) false)
    else Rect.snocCap R w (ins1Star1 R2 j)

def ins1Star2 : Rect → ℕ → Rect
  | Rect.leaf, _ => Rect.cap Rect.leaf
  | Rect.cap R, i => Rect.cap (ins1Star2 R i)
  | Rect.snocLeaf R w, i => Rect.snocCap R (insTrailT w i) Rect.leaf
  | Rect.snocCap R w R2, i =>
    if rectTouchesW R2 then Rect.snocCap R (insTrailT w i) (ins1Star2 R2 0)
    else Rect.snocCap R w (ins1Star2 R2 i)

def del1 : Rect → Rect × Bool × ℕ
  | Rect.leaf => (Rect.leaf, true, 0)
  | Rect.cap R =>
    if R = Rect.leaf then (Rect.leaf, true, 0)
    else let p := del1 R; (Rect.cap p.1, p.2.1, p.2.2)
  | Rect.snocLeaf R _ => (R, false, rectRightH R - 1)
  | Rect.snocCap R w R2 =>
    if R2 = Rect.leaf then (Rect.snocLeaf R (delTrailT w), true, trailF w)
    else if rectTouchesW R2 then
      let p := del1 R2
      (Rect.snocCap R (delTrailT w) p.1, true, trailF w)
    else
      let p := del1 R2
      (Rect.snocCap R w p.1, p.2.1, p.2.2)

lemma ins1Star1_size (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    rectSize (ins1Star1 R j) = rectSize R + 1 := by
  induction R with
  | leaf => simp [ins1Star1, rectSize]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectSize]
    · simp only [rectRightH] at hj
      simp [rectSize, ih (by omega)]
  | snocLeaf R w _ => simp [ins1Star1, rectSize]
  | snocCap R w R2 _ ih2 =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectSize]
    · simp only [rectRightH] at hj
      simp [rectSize, ih2 (by omega)]; omega

lemma ins1Star1_leftH (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    rectLeftH (ins1Star1 R j) = rectLeftH R := by
  induction R with
  | leaf => simp [ins1Star1, rectLeftH]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectLeftH]
    · simp only [rectRightH] at hj
      simp [rectLeftH, ih (by omega)]
  | snocLeaf R w _ => simp [ins1Star1, rectLeftH]
  | snocCap R w R2 _ _ =>
    simp only [ins1Star1]; split_ifs <;> simp [rectLeftH]

lemma ins1Star1_rightH (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    rectRightH (ins1Star1 R j) = rectRightH R - j := by
  induction R with
  | leaf => simp [rectRightH] at hj; subst hj; simp [ins1Star1, rectRightH]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectRightH]; omega
    · simp only [rectRightH] at hj ⊢; rw [ih (by omega)]; omega
  | snocLeaf R w _ => simp [rectRightH] at hj; subst hj; simp [ins1Star1, rectRightH]
  | snocCap R w R2 _ ih2 =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectRightH]; omega
    · simp only [rectRightH] at hj ⊢; rw [ih2 (by omega)]; omega

lemma ins1Star1_touchesW (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    rectTouchesW (ins1Star1 R j) = false := by
  induction R with
  | leaf => simp [ins1Star1, rectTouchesW]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectTouchesW]
    · simp only [rectRightH] at hj; exact ih (by omega)
  | snocLeaf R w _ => simp [ins1Star1, rectTouchesW]
  | snocCap R w R2 _ _ =>
    simp only [ins1Star1]; split_ifs <;> simp [rectTouchesW]

lemma ins1Star1_lNE (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    rectLNE (ins1Star1 R j) = j := by
  induction R with
  | leaf => simp [rectRightH] at hj; subst hj; simp [ins1Star1, rectLNE]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectLNE]; omega
    · simp only [rectRightH] at hj; exact ih (by omega)
  | snocLeaf R w _ => simp [rectRightH] at hj; subst hj; simp [ins1Star1, rectLNE]
  | snocCap R w R2 _ ih2 =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [rectLNE]; omega
    · simp only [rectRightH] at hj
      have hj' : j < rectRightH R2 := by omega
      simp [rectLNE, ins1Star1_touchesW R2 j hj', ih2 hj']

lemma ins1Star1_valid (R : Rect) (hV : rectValid R) (j : ℕ) (hj : j < rectRightH R) :
    rectValid (ins1Star1 R j) := by
  induction R with
  | leaf => simp [ins1Star1, rectValid, rectRightH]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · exact ⟨hV, by simp [rectRightH], by simp [List.count_replicate]⟩
    · simp only [rectRightH] at hj; exact ih hV (by omega)
  | snocLeaf R w _ => exact ⟨hV, by simp [rectRightH], by simp⟩
  | snocCap R w R2 _ ih2 =>
    rcases hV with ⟨hV1, hV2, hcf, hct⟩
    simp only [ins1Star1]
    split_ifs with h
    · exact ⟨⟨hV1, hV2, hcf, hct⟩, by simp [rectRightH], by simp [List.count_replicate]⟩
    · simp only [rectRightH] at hj
      have hj' : j < rectRightH R2 := by omega
      refine ⟨hV1, ih2 hV2 hj', hcf, ?_⟩
      rw [ins1Star1_leftH R2 j hj', hct]

lemma ins1Star2_size (R : Rect) (i : ℕ) :
    rectSize (ins1Star2 R i) = rectSize R + 1 := by
  induction R generalizing i with
  | leaf => simp [ins1Star2, rectSize]
  | cap R ih => simp [ins1Star2, rectSize, ih]
  | snocLeaf R w _ => simp [ins1Star2, rectSize]
  | snocCap R w R2 _ ih2 =>
    simp only [ins1Star2]; split_ifs <;> simp [rectSize, ih2] <;> omega

lemma ins1Star2_touchesW (R : Rect) (i : ℕ) :
    rectTouchesW (ins1Star2 R i) = rectTouchesW R := by
  induction R generalizing i with
  | leaf => rfl
  | cap R ih => simpa [ins1Star2, rectTouchesW] using ih i
  | snocLeaf _ _ _ => rfl
  | snocCap _ _ _ _ _ => simp only [ins1Star2]; split_ifs <;> rfl

lemma ins1Star2_leftH (R : Rect) (i : ℕ) :
    rectLeftH (ins1Star2 R i) = if rectTouchesW R then rectLeftH R + 1 else rectLeftH R := by
  induction R generalizing i with
  | leaf => simp [ins1Star2, rectLeftH, rectTouchesW]
  | cap R ih =>
    simp only [ins1Star2, rectLeftH, rectTouchesW, ih i]
    by_cases h : rectTouchesW R = true <;> simp [h]
  | snocLeaf _ _ _ => simp [ins1Star2, rectLeftH, rectTouchesW]
  | snocCap _ _ R2 _ _ =>
    simp only [ins1Star2, rectTouchesW]
    split_ifs <;> simp_all [rectLeftH]

lemma ins1Star2_rightH (R : Rect) (i : ℕ) :
    rectRightH (ins1Star2 R i) = rectRightH R + 1 := by
  induction R generalizing i with
  | leaf => simp [ins1Star2, rectRightH]
  | cap R ih => simp [ins1Star2, rectRightH, ih]
  | snocLeaf _ _ _ => simp [ins1Star2, rectRightH]
  | snocCap _ _ _ _ ih2 =>
    simp only [ins1Star2]; split_ifs <;> simp [rectRightH, ih2]

lemma ins1Star2_lNE (R : Rect) (hV : rectValid R) (i : ℕ) (hi : i ≤ rectLNE R) :
    rectLNE (ins1Star2 R i) = i := by
  induction R generalizing i with
  | leaf => simp [rectLNE] at hi; subst hi; simp [ins1Star2, rectLNE]
  | cap R ih => exact ih hV i hi
  | snocLeaf R w _ =>
    rcases hV with ⟨_, _, hct⟩
    simp only [rectLNE] at hi
    have hi' : i ≤ trailF w := by rw [trailF_eq_length_of_count_true_zero w hct]; exact hi
    simp [ins1Star2, rectLNE, rectTouchesW, trailF_insTrailT w i hi']
  | snocCap R w R2 _ ih2 =>
    rcases hV with ⟨_, hV2, _, _⟩
    simp only [ins1Star2]
    split_ifs with htw
    · simp only [rectLNE, htw] at hi
      simp [rectLNE, ins1Star2_touchesW, htw, trailF_insTrailT w i hi]
    · simp only [rectLNE, htw] at hi
      simp [rectLNE, ins1Star2_touchesW, htw, ih2 hV2 i hi]

lemma ins1Star2_valid (R : Rect) (hV : rectValid R) (i : ℕ) (hi : i ≤ rectLNE R) :
    rectValid (ins1Star2 R i) := by
  induction R generalizing i with
  | leaf => simp [ins1Star2, rectValid]
  | cap R ih => exact ih hV i hi
  | snocLeaf R w _ =>
    rcases hV with ⟨hV1, hcf, hct⟩
    simp only [rectLNE] at hi
    have hi' : i ≤ trailF w := by rw [trailF_eq_length_of_count_true_zero w hct]; exact hi
    refine ⟨hV1, trivial, ?_, ?_⟩
    · rw [count_false_insTrailT w i hi', hcf]
    · rw [count_true_insTrailT w i hi', hct]; rfl
  | snocCap R w R2 _ ih2 =>
    rcases hV with ⟨hV1, hV2, hcf, hct⟩
    simp only [ins1Star2]
    split_ifs with htw
    · simp only [rectLNE, htw] at hi
      refine ⟨hV1, ih2 hV2 0 (by simp), ?_, ?_⟩
      · rw [count_false_insTrailT w i hi, hcf]
      · rw [count_true_insTrailT w i hi, hct, ins1Star2_leftH R2 0, htw]; simp
    · simp only [rectLNE, htw] at hi
      refine ⟨hV1, ih2 hV2 i hi, hcf, ?_⟩
      rw [ins1Star2_leftH R2 i]; simp [htw, hct]

lemma ins1Star1_ne_leaf (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    ins1Star1 R j ≠ Rect.leaf := by
  intro h
  have h1 := ins1Star1_size R j hj
  rw [h, rectSize] at h1
  have := rectSize_pos R
  omega

lemma ins1Star2_ne_leaf (R : Rect) (i : ℕ) :
    ins1Star2 R i ≠ Rect.leaf := by
  intro h
  have h1 := ins1Star2_size R i
  rw [h, rectSize] at h1
  have := rectSize_pos R
  omega

lemma del1_ins1Star1 (R : Rect) (j : ℕ) (hj : j < rectRightH R) :
    del1 (ins1Star1 R j) = (R, false, j) := by
  induction R with
  | leaf => simp [rectRightH] at hj; subst hj; simp [ins1Star1, del1, rectRightH]
  | cap R ih =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [del1, rectRightH]; omega
    · simp only [rectRightH] at hj
      have hj' : j < rectRightH R := by omega
      simp [del1, ins1Star1_ne_leaf R j hj', ih hj']
  | snocLeaf R w _ => simp [rectRightH] at hj; subst hj; simp [ins1Star1, del1, rectRightH]
  | snocCap R w R2 _ ih2 =>
    simp only [ins1Star1]
    split_ifs with h
    · simp [del1, rectRightH]; omega
    · simp only [rectRightH] at hj
      have hj' : j < rectRightH R2 := by omega
      simp [del1, ins1Star1_ne_leaf R2 j hj', ins1Star1_touchesW R2 j hj', ih2 hj']

lemma del1_ins1Star2 (R : Rect) (hV : rectValid R) (i : ℕ) (hi : i ≤ rectLNE R) :
    del1 (ins1Star2 R i) = (R, true, i) := by
  induction R generalizing i with
  | leaf => simp [rectLNE] at hi; subst hi; simp [ins1Star2, del1]
  | cap R ih => simp [ins1Star2, del1, ins1Star2_ne_leaf R i, ih hV i hi]
  | snocLeaf R w _ =>
    rcases hV with ⟨_, _, hct⟩
    simp only [rectLNE] at hi
    have hi' : i ≤ trailF w := by rw [trailF_eq_length_of_count_true_zero w hct]; exact hi
    simp [ins1Star2, del1, delTrailT_insTrailT w i hi', trailF_insTrailT w i hi']
  | snocCap R w R2 _ ih2 =>
    rcases hV with ⟨_, hV2, _, _⟩
    simp only [ins1Star2]
    split_ifs with htw
    · simp only [rectLNE, htw] at hi
      simp [del1, ins1Star2_ne_leaf R2 0, ins1Star2_touchesW, htw,
        ih2 hV2 0 (by simp), delTrailT_insTrailT w i hi, trailF_insTrailT w i hi]
    · simp only [rectLNE, htw] at hi
      simp [del1, ins1Star2_ne_leaf R2 i, ins1Star2_touchesW, htw, ih2 hV2 i hi]

lemma del1_props (R : Rect) (hV : rectValid R) (hS : 2 ≤ rectSize R) :
    let p := del1 R
    rectValid p.1 ∧
    rectSize p.1 + 1 = rectSize R ∧
    (p.2.1 = false → p.2.2 < rectRightH p.1 ∧ ins1Star1 p.1 p.2.2 = R) ∧
    (p.2.1 = true → p.2.2 ≤ rectLNE p.1 ∧ ins1Star2 p.1 p.2.2 = R) := by
  induction R with
  | leaf => simp [rectSize] at hS
  | cap R ih =>
    simp only [del1]
    split_ifs with hleaf
    · subst hleaf; simp [rectValid, rectSize, rectLNE, ins1Star2]
    · have hS' : 2 ≤ rectSize R := by
        have hp := rectSize_pos R
        have hne1 : rectSize R ≠ 1 := fun h => hleaf ((rectSize_eq_one_iff R).mp h)
        omega
      rcases ih hV hS' with ⟨hV1, hSz, hF, hT⟩
      refine ⟨hV1, by simp [rectSize]; omega, ?_, ?_⟩
      · intro hf
        rcases hF hf with ⟨hlt, hins⟩
        refine ⟨by simp [rectRightH]; omega, ?_⟩
        simp only [ins1Star1]
        have hne : (del1 R).2.2 ≠ rectRightH (del1 R).1 := by omega
        simp [hne, hins]
      · intro ht
        rcases hT ht with ⟨hle, hins⟩
        exact ⟨hle, by simp [ins1Star2, hins]⟩
  | snocLeaf R w _ =>
    rcases hV with ⟨hVR, hcf, hct⟩
    have hrpos := rectRightH_pos R
    have hw : w = List.replicate (rectRightH R - 1) false := by
      rw [eq_replicate_false_of_count_true_zero w hct,
          length_eq_count_false_of_count_true_zero w hct, hcf]
    simp only [del1]
    refine ⟨hVR, by simp [rectSize], ?_, by simp⟩
    intro _
    refine ⟨by omega, ?_⟩
    cases R with
    | leaf => simp [rectRightH] at hw ⊢; subst hw; rfl
    | cap R' => simp only [ins1Star1, rectRightH] at hw ⊢; simp [hw]
    | snocLeaf R' w' => simp [rectRightH] at hw ⊢; subst hw; rfl
    | snocCap R' w' R2' => simp only [ins1Star1, rectRightH] at hw ⊢; simp [hw]
  | snocCap R w R2 _ ih2 =>
    rcases hV with ⟨hVR, hVR2, hcf, hct⟩
    have hct_pos : 0 < w.count true := by rw [hct]; exact rectLeftH_pos R2
    simp only [del1]
    split_ifs with hleaf htw
    · subst hleaf
      have hct0 : (delTrailT w).count true = 0 := by
        rw [count_true_delTrailT w hct_pos, hct]; rfl
      refine ⟨⟨hVR, (count_false_delTrailT w hct_pos).trans hcf, hct0⟩,
        by simp [rectSize], by simp, ?_⟩
      intro _
      refine ⟨?_, by simp [ins1Star2, insTrailT_delTrailT w hct_pos]⟩
      simp only [rectLNE]
      rw [← trailF_eq_length_of_count_true_zero _ hct0]
      exact trailF_le_trailF_delTrailT w hct_pos
    · have hS2 : 2 ≤ rectSize R2 := by
        have hp := rectSize_pos R2
        have hne1 : rectSize R2 ≠ 1 := fun h => hleaf ((rectSize_eq_one_iff R2).mp h)
        omega
      rcases ih2 hVR2 hS2 with ⟨hV2', hSz2, hF2, hT2⟩
      have hT_true : (del1 R2).2.1 = true := by
        cases hb : (del1 R2).2.1 with
        | true => rfl
        | false =>
          rcases hF2 hb with ⟨hlt, hins⟩
          have := ins1Star1_touchesW _ _ hlt
          rw [hins, htw] at this
          exact absurd this (by decide)
      rcases hT2 hT_true with ⟨hle2, hins2⟩
      have htw' : rectTouchesW (del1 R2).1 = true := by
        have := ins1Star2_touchesW (del1 R2).1 (del1 R2).2.2
        rw [hins2] at this
        exact this.symm.trans htw
      have hlne0 : rectLNE (del1 R2).1 = 0 := rectLNE_eq_zero_of_touchesW _ htw'
      have hidx0 : (del1 R2).2.2 = 0 := by omega
      have hlh : rectLeftH (del1 R2).1 = rectLeftH R2 - 1 := by
        have := ins1Star2_leftH (del1 R2).1 (del1 R2).2.2
        rw [hins2, htw'] at this; simp at this; omega
      refine ⟨⟨hVR, hV2', (count_false_delTrailT w hct_pos).trans hcf, ?_⟩,
        by simp [rectSize]; omega, by simp, ?_⟩
      · rw [count_true_delTrailT w hct_pos, hct, hlh]
      · intro _
        refine ⟨?_, ?_⟩
        · simp only [rectLNE, htw', ↓reduceIte]
          exact trailF_le_trailF_delTrailT w hct_pos
        · simp only [ins1Star2, htw', ↓reduceIte, insTrailT_delTrailT w hct_pos]
          rw [← hidx0, hins2]
    · have hS2 : 2 ≤ rectSize R2 := by
        have hp := rectSize_pos R2
        have hne1 : rectSize R2 ≠ 1 := fun h => hleaf ((rectSize_eq_one_iff R2).mp h)
        omega
      rcases ih2 hVR2 hS2 with ⟨hV2', hSz2, hF2, hT2⟩
      have hlh : rectLeftH (del1 R2).1 = rectLeftH R2 := by
        cases hb : (del1 R2).2.1 with
        | false =>
          rcases hF2 hb with ⟨hlt, hins⟩
          have h1 := ins1Star1_leftH (del1 R2).1 (del1 R2).2.2 hlt
          rw [hins] at h1; exact h1.symm
        | true =>
          rcases hT2 hb with ⟨_, hins⟩
          have htw' : rectTouchesW (del1 R2).1 = false := by
            have := ins1Star2_touchesW (del1 R2).1 (del1 R2).2.2
            rw [hins] at this
            cases hc : rectTouchesW (del1 R2).1 with
            | false => rfl
            | true => rw [hc] at this; exact absurd this htw
          have := ins1Star2_leftH (del1 R2).1 (del1 R2).2.2
          rw [hins, htw'] at this; simpa using this.symm
      refine ⟨⟨hVR, hV2', hcf, hct.trans hlh.symm⟩,
        by simp [rectSize]; omega, ?_, ?_⟩
      · intro hf
        rcases hF2 hf with ⟨hlt, hins⟩
        refine ⟨by simp [rectRightH]; omega, ?_⟩
        simp only [ins1Star1]
        have hne : (del1 R2).2.2 ≠ rectRightH (del1 R2).1 := by omega
        simp [hne, hins]
      · intro ht
        rcases hT2 ht with ⟨hle2, hins2⟩
        have htw' : rectTouchesW (del1 R2).1 = false := by
          have := ins1Star2_touchesW (del1 R2).1 (del1 R2).2.2
          rw [hins2] at this
          cases hc : rectTouchesW (del1 R2).1 with
          | false => rfl
          | true => rw [hc] at this; exact absurd this htw
        refine ⟨?_, ?_⟩
        · simp [rectLNE, htw', hle2]
        · simp [ins1Star2, htw', hins2]

def rectLbl1 (n : ℕ) (x : RectSet n) : ℕ × ℕ := (rectRightH x.1, rectLNE x.1)

def rectStep1Inv (n : ℕ) :
    (Σ x : RectSet n, T1Child (rectLbl1 n x).1 (rectLbl1 n x).2) → RectSet (n + 1)
  | ⟨x, Sum.inl j⟩ =>
    ⟨ins1Star1 x.1 j.val, ins1Star1_valid x.1 x.2.1 j.val j.isLt,
     by rw [ins1Star1_size x.1 j.val j.isLt, x.2.2]⟩
  | ⟨x, Sum.inr i⟩ =>
    ⟨ins1Star2 x.1 i.val, ins1Star2_valid x.1 x.2.1 i.val (Nat.lt_succ_iff.mp i.isLt),
     by rw [ins1Star2_size x.1 i.val, x.2.2]⟩

private lemma sum_inl_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (x : Fin a) (y : Fin a') (hx : x.val = y.val) :
    (Sum.inl x : Fin a ⊕ Fin b) ≍ (Sum.inl y : Fin a' ⊕ Fin b') := by
  subst ha hb; exact heq_of_eq (congrArg Sum.inl (Fin.ext hx))

private lemma sum_inr_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (x : Fin b) (y : Fin b') (hx : x.val = y.val) :
    (Sum.inr x : Fin a ⊕ Fin b) ≍ (Sum.inr y : Fin a' ⊕ Fin b') := by
  subst ha hb; exact heq_of_eq (congrArg Sum.inr (Fin.ext hx))

def rectStep1To (n : ℕ) (z : RectSet (n + 1)) :
    Σ x : RectSet n, T1Child (rectLbl1 n x).1 (rectLbl1 n x).2 :=
  have hS : 2 ≤ rectSize z.1 := by have := z.2.2; omega
  have hp := del1_props z.1 z.2.1 hS
  let x : RectSet n := ⟨(del1 z.1).1, hp.1, by have := hp.2.1; have := z.2.2; omega⟩
  match hb : (del1 z.1).2.1 with
  | false => ⟨x, Sum.inl ⟨(del1 z.1).2.2, (hp.2.2.1 hb).1⟩⟩
  | true => ⟨x, Sum.inr ⟨(del1 z.1).2.2, Nat.lt_succ_of_le (hp.2.2.2 hb).1⟩⟩

def rectStep1 (n : ℕ) :
    RectSet (n + 1) ≃ Σ x : RectSet n, T1Child (rectLbl1 n x).1 (rectLbl1 n x).2 where
  toFun := rectStep1To n
  invFun := rectStep1Inv n
  left_inv z := by
    apply Subtype.ext
    have hS : 2 ≤ rectSize z.1 := by have := z.2.2; omega
    have hp := del1_props z.1 z.2.1 hS
    unfold rectStep1To
    split <;> rename_i hb
    · exact (hp.2.2.1 hb).2
    · exact (hp.2.2.2 hb).2
  right_inv := by
    rintro ⟨x, c⟩
    cases c with
    | inl j =>
      have hd := del1_ins1Star1 x.1 j.val j.isLt
      have h1 : (del1 (ins1Star1 x.1 j.val)).1 = x.1 := by rw [hd]
      have h2 : (del1 (ins1Star1 x.1 j.val)).2.1 = false := by rw [hd]
      have h3 : (del1 (ins1Star1 x.1 j.val)).2.2 = j.val := by rw [hd]
      dsimp only [rectStep1Inv, rectStep1To]
      split <;> rename_i hb
      · apply Sigma.ext
        · exact Subtype.ext h1
        · exact sum_inl_heq (congrArg rectRightH h1) (congrArg (fun R => rectLNE R + 1) h1) _ _ h3
      · rw [h2] at hb; cases hb
    | inr i =>
      have hd := del1_ins1Star2 x.1 x.2.1 i.val (Nat.lt_succ_iff.mp i.isLt)
      have h1 : (del1 (ins1Star2 x.1 i.val)).1 = x.1 := by rw [hd]
      have h2 : (del1 (ins1Star2 x.1 i.val)).2.1 = true := by rw [hd]
      have h3 : (del1 (ins1Star2 x.1 i.val)).2.2 = i.val := by rw [hd]
      dsimp only [rectStep1Inv, rectStep1To]
      split <;> rename_i hb
      · rw [h2] at hb; cases hb
      · apply Sigma.ext
        · exact Subtype.ext h1
        · exact sum_inr_heq (congrArg rectRightH h1) (congrArg (fun R => rectLNE R + 1) h1) _ _ h3

def equivRectT1 : ∀ n, Σ' (e : RectSet n ≃ (T1Layer n).1),
    ∀ x : RectSet n, (T1Layer n).2 (e x) = rectLbl1 n x :=
  equivOfGenTree T1Child t1Next RectSet rectLbl1
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨Rect.leaf, trivial, rfl⟩
      left_inv := fun ⟨R, _, hS⟩ => Subtype.ext ((rectSize_eq_one_iff R).mp hS).symm
      right_inv := fun _ => rfl }
    (fun ⟨R, _, hS⟩ => by
      have h := (rectSize_eq_one_iff R).mp hS
      simp [rectLbl1, h, rectRightH, rectLNE])
    rectStep1
    (fun n x c => by
      cases c with
      | inl j =>
        change rectLbl1 (n + 1) (rectStep1Inv n ⟨x, Sum.inl j⟩) = t1Next _ _ (Sum.inl j)
        simp [rectStep1Inv, rectLbl1, t1Next,
          ins1Star1_rightH x.1 j.val j.isLt, ins1Star1_lNE x.1 j.val j.isLt]
      | inr i =>
        change rectLbl1 (n + 1) (rectStep1Inv n ⟨x, Sum.inr i⟩) = t1Next _ _ (Sum.inr i)
        simp [rectStep1Inv, rectLbl1, t1Next,
          ins1Star2_rightH x.1 i.val,
          ins1Star2_lNE x.1 x.2.1 i.val (Nat.lt_succ_iff.mp i.isLt)])

-- ============================================================================
-- Part 5: Generating Tree T2 on Rect (RectSet n ≃ (T2Layer n).1)
-- ============================================================================

private lemma list_eq_replicate_false_of_count_true_zero :
    ∀ w : List Bool, w.count true = 0 → w = List.replicate (w.count false) false
  | [], _ => rfl
  | true :: ws, h => by simp at h
  | false :: ws, h => by
    have h' : ws.count true = 0 := by simpa using h
    have ih := list_eq_replicate_false_of_count_true_zero ws h'
    simp [List.replicate_succ]
    exact ih

private def concatRect (R1 : Rect) (w : List Bool) : Rect → Rect
  | .leaf => .snocLeaf R1 w
  | .cap R2 => .snocCap R1 w R2
  | .snocLeaf R2 w2 => .snocLeaf (concatRect R1 w R2) w2
  | .snocCap R2 w2 R3 => .snocCap (concatRect R1 w R2) w2 R3

private lemma concatRect_size (R1 : Rect) (w : List Bool) (R2 : Rect) :
    rectSize (concatRect R1 w R2) = rectSize R1 + rectSize R2 := by
  induction R2 with
  | leaf => simp [concatRect, rectSize]
  | cap R2 _ => simp [concatRect, rectSize]
  | snocLeaf R2 w2 ih => simp [concatRect, rectSize, ih]; omega
  | snocCap R2 w2 R3 ih _ => simp [concatRect, rectSize, ih]; omega

private lemma concatRect_numBlocks (R1 : Rect) (w : List Bool) (R2 : Rect) :
    rectNumBlocks (concatRect R1 w R2) = rectNumBlocks R1 + rectNumBlocks R2 := by
  induction R2 with
  | leaf => simp [concatRect, rectNumBlocks]
  | cap R2 _ => simp [concatRect, rectNumBlocks]
  | snocLeaf R2 w2 ih => simp [concatRect, rectNumBlocks, ih]; omega
  | snocCap R2 w2 R3 ih _ => simp [concatRect, rectNumBlocks, ih]; omega

private lemma concatRect_rightH (R1 : Rect) (w : List Bool) (R2 : Rect) :
    rectRightH (concatRect R1 w R2) = rectRightH R2 := by
  cases R2 <;> rfl

private lemma concatRect_leftH (R1 : Rect) (w : List Bool) (R2 : Rect) :
    rectLeftH (concatRect R1 w R2) = rectLeftH R1 := by
  induction R2 with
  | leaf => rfl
  | cap R2 _ => rfl
  | snocLeaf R2 w2 ih => exact ih
  | snocCap R2 w2 R3 ih _ => exact ih

private lemma concatRect_lT2 (R1 : Rect) (w : List Bool) (R2 : Rect) :
    rectLT2 (concatRect R1 w R2) = rectLT2 R2 := by
  cases R2 <;> rfl

private lemma concatRect_valid (R1 : Rect) (w : List Bool) (R2 : Rect)
    (h1 : rectValid R1) (h2 : rectValid R2)
    (hf : w.count false = rectRightH R1 - 1) (ht : w.count true = rectLeftH R2 - 1) :
    rectValid (concatRect R1 w R2) := by
  induction R2 with
  | leaf =>
    simp [concatRect, rectValid, rectLeftH] at ht ⊢
    exact ⟨h1, hf, ht⟩
  | cap R2 _ =>
    simp [concatRect, rectValid, rectLeftH] at h2 ht ⊢
    exact ⟨h1, h2, hf, ht⟩
  | snocLeaf R2 w2 ih =>
    rcases h2 with ⟨hv2, hf2, ht2⟩
    simp [concatRect, rectValid, concatRect_rightH]
    exact ⟨ih hv2 ht, hf2, ht2⟩
  | snocCap R2 w2 R3 ih _ =>
    rcases h2 with ⟨hv2, hv3, hf2, ht2⟩
    simp [concatRect, rectValid, concatRect_rightH]
    exact ⟨ih hv2 ht, hv3, hf2, ht2⟩

private def splitRight : Rect → ℕ → Rect × List Bool × Rect
  | .snocLeaf R1 w, 1 => (R1, w, .leaf)
  | .snocCap R1 w R2, 1 => (R1, w, .cap R2)
  | .snocLeaf R1 w, t + 2 =>
    let res := splitRight R1 (t + 1)
    (res.1, res.2.1, .snocLeaf res.2.2 w)
  | .snocCap R1 w R2, t + 2 =>
    let res := splitRight R1 (t + 1)
    (res.1, res.2.1, .snocCap res.2.2 w R2)
  | R, _ => (R, [], .leaf)

private lemma splitRight_spec (R : Rect) (hV : rectValid R) (t : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t < rectNumBlocks R) :
    let res := splitRight R t
    rectValid res.1 ∧ rectValid res.2.2 ∧
    res.2.1.count false = rectRightH res.1 - 1 ∧
    res.2.1.count true = rectLeftH res.2.2 - 1 ∧
    rectSize res.1 + rectSize res.2.2 = rectSize R ∧
    rectNumBlocks res.1 = rectNumBlocks R - t ∧
    rectNumBlocks res.2.2 = t ∧
    rectRightH res.2.2 = rectRightH R ∧
    rectLeftH res.1 = rectLeftH R ∧
    rectLT2 res.2.2 = rectLT2 R ∧
    concatRect res.1 res.2.1 res.2.2 = R := by
  induction R generalizing t with
  | leaf => simp [rectNumBlocks] at ht2; omega
  | cap _ => simp [rectNumBlocks] at ht2; omega
  | snocLeaf R1 w ih =>
    rcases hV with ⟨hV1, hf, ht⟩
    cases t with
    | zero => omega
    | succ t' =>
      cases t' with
      | zero =>
        simp [splitRight, rectValid, rectSize, rectNumBlocks, rectRightH, rectLeftH, rectLT2, concatRect]
        exact ⟨hV1, hf, ht⟩
      | succ k =>
        have ht2' : k + 1 < rectNumBlocks R1 := by simp [rectNumBlocks] at ht2; omega
        have h := ih hV1 (k + 1) (by omega) ht2'
        rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        simp only [splitRight]
        refine ⟨h1, ⟨h2, by rw [h8]; exact hf, ht⟩, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [rectSize]; omega
        · simp [rectNumBlocks]; omega
        · simp [rectNumBlocks]; omega
        · simp [rectRightH]
        · simp [rectLeftH, h9]
        · simp [rectLT2]
        · simp [concatRect, h11]
  | snocCap R1 w R2 ih _ =>
    rcases hV with ⟨hV1, hV2, hf, ht⟩
    cases t with
    | zero => omega
    | succ t' =>
      cases t' with
      | zero =>
        refine ⟨hV1, hV2, hf, by simp [splitRight, rectLeftH, ht], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [splitRight, rectSize]
        · simp [splitRight, rectNumBlocks]
        · simp [splitRight, rectNumBlocks]
        · simp [splitRight, rectRightH]
        · simp [splitRight, rectLeftH]
        · simp [splitRight, rectLT2]
        · simp [splitRight, concatRect]
      | succ k =>
        have ht2' : k + 1 < rectNumBlocks R1 := by simp [rectNumBlocks] at ht2; omega
        have h := ih hV1 (k + 1) (by omega) ht2'
        rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        simp only [splitRight]
        refine ⟨h1, ⟨h2, hV2, by rw [h8]; exact hf, ht⟩, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [rectSize]; omega
        · simp [rectNumBlocks]; omega
        · simp [rectNumBlocks]; omega
        · simp [rectRightH]
        · simp [rectLeftH, h9]
        · simp [rectLT2]
        · simp [concatRect, h11]

private lemma splitRight_concatRect (R1 : Rect) (w : List Bool) (R2 : Rect) :
    splitRight (concatRect R1 w R2) (rectNumBlocks R2) = (R1, w, R2) := by
  induction R2 with
  | leaf => rfl
  | cap R2 _ => rfl
  | snocLeaf R2 w2 ih =>
    have hb : 0 < rectNumBlocks R2 := rectNumBlocks_pos R2
    obtain ⟨k, hk⟩ : ∃ k, rectNumBlocks R2 = k + 1 := ⟨rectNumBlocks R2 - 1, by omega⟩
    simp only [concatRect, rectNumBlocks, hk, splitRight]
    rw [← hk, ih]
  | snocCap R2 w2 R3 ih _ =>
    have hb : 0 < rectNumBlocks R2 := rectNumBlocks_pos R2
    obtain ⟨k, hk⟩ : ∃ k, rectNumBlocks R2 = k + 1 := ⟨rectNumBlocks R2 - 1, by omega⟩
    simp only [concatRect, rectNumBlocks, hk, splitRight]
    rw [← hk, ih]

private def splitInner : Rect → ℕ → Rect × List Bool × Rect
  | R, i =>
    if i < rectLT2 R then
      match R with
      | .cap R1 =>
        let res := splitInner R1 i
        (.cap res.1, false :: res.2.1, res.2.2)
      | .snocCap R1 w R2 =>
        let res := splitInner R2 i
        (.snocCap R1 w res.1, false :: res.2.1, res.2.2)
      | _ => (R, [], .leaf)
    else
      let res := splitRight R (i - rectLT2 R + 1)
      (res.1, true :: res.2.1, res.2.2)

private lemma splitInner_spec (R : Rect) (hV : rectValid R) (i : ℕ)
    (hi : i < (rectNumBlocks R - 1) + rectLT2 R) :
    let res := splitInner R i
    rectValid res.1 ∧ rectValid res.2.2 ∧
    res.2.1.count false = rectRightH res.1 - 1 ∧
    res.2.1.count true = rectLeftH res.2.2 ∧
    rectSize res.1 + rectSize res.2.2 = rectSize R ∧
    rectLeftH res.1 = rectLeftH R ∧
    (rectNumBlocks res.2.2 - 1) + rectLT2 res.2.2 = i := by
  induction R with
  | leaf => simp [rectNumBlocks, rectLT2] at hi
  | snocLeaf R1 w _ =>
    have hlt : ¬ i < rectLT2 (Rect.snocLeaf R1 w) := by simp [rectLT2]
    unfold splitInner; simp only [hlt, ↓reduceIte]; simp only [rectLT2, Nat.sub_zero]
    have ht1 : 1 ≤ i + 1 := by omega
    have ht2 : i + 1 < rectNumBlocks (Rect.snocLeaf R1 w) := by
      have := rectNumBlocks_pos R1; simp [rectNumBlocks, rectLT2] at hi ⊢; omega
    have hs := splitRight_spec (.snocLeaf R1 w) hV (i + 1) ht1 ht2
    rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hlh := rectLeftH_pos (splitRight (Rect.snocLeaf R1 w) (i + 1)).2.2
    refine ⟨h1, h2, ?_, ?_, h5, h9, ?_⟩
    · simp [h3]
    · simp [h4]; omega
    · rw [h7, h10]; simp [rectLT2]
  | cap R1 ih =>
    have hlt : i < rectLT2 (Rect.cap R1) := by simpa [rectNumBlocks, rectLT2] using hi
    unfold splitInner; simp only [hlt, ↓reduceIte]
    have hi1 : i < (rectNumBlocks R1 - 1) + rectLT2 R1 := by simpa [rectLT2] using hlt
    rcases ih hV hi1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hrh := rectRightH_pos (splitInner R1 i).1
    refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7⟩
    · simp [rectRightH, h3]; omega
    · simp [h4]
    · simp only [rectSize]; omega
    · simp [rectLeftH, h6]
  | snocCap R1 w R2 _ ih2 =>
    rcases hV with ⟨hV1, hV2, hf, ht⟩
    by_cases hlt : i < rectLT2 (Rect.snocCap R1 w R2)
    · unfold splitInner; simp only [hlt, ↓reduceIte]
      have hi2 : i < (rectNumBlocks R2 - 1) + rectLT2 R2 := by simpa [rectLT2] using hlt
      rcases ih2 hV2 hi2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hrh := rectRightH_pos (splitInner R2 i).1
      refine ⟨⟨hV1, h1, hf, by rw [h6]; exact ht⟩, h2, ?_, ?_, ?_, ?_, h7⟩
      · simp [rectRightH, h3]; omega
      · simp [h4]
      · simp only [rectSize]; omega
      · simp [rectLeftH]
    · unfold splitInner; simp only [hlt, ↓reduceIte]
      have ht1 : 1 ≤ i - rectLT2 (Rect.snocCap R1 w R2) + 1 := by omega
      have ht2 : i - rectLT2 (Rect.snocCap R1 w R2) + 1 < rectNumBlocks (Rect.snocCap R1 w R2) := by
        have := rectNumBlocks_pos R1; simp [rectNumBlocks] at hi ⊢; omega
      have hs := splitRight_spec (.snocCap R1 w R2) ⟨hV1, hV2, hf, ht⟩ (i - rectLT2 (Rect.snocCap R1 w R2) + 1) ht1 ht2
      rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      have hlh := rectLeftH_pos (splitRight (Rect.snocCap R1 w R2) (i - rectLT2 (Rect.snocCap R1 w R2) + 1)).2.2
      refine ⟨h1, h2, ?_, ?_, h5, h9, ?_⟩
      · simp [h3]
      · simp [h4]; omega
      · rw [h7, h10]; omega

private def mergeInner : Rect → List Bool → Rect → Rect × ℕ
  | Rl, true :: wm, Rr =>
    let Rp := concatRect Rl wm Rr
    (Rp, rectLT2 Rp + (rectNumBlocks Rr - 1))
  | .cap Rl, false :: ws, Rr =>
    let (Rp, i) := mergeInner Rl ws Rr
    (.cap Rp, i)
  | .snocCap R1 w Rl, false :: ws, Rr =>
    let (Rp, i) := mergeInner Rl ws Rr
    (.snocCap R1 w Rp, i)
  | Rl, _, _ => (Rl, 0)

private lemma mergeInner_spec (ws : List Bool) (Rl Rr : Rect)
    (hVl : rectValid Rl) (hVr : rectValid Rr)
    (hf : ws.count false = rectRightH Rl - 1) (ht : ws.count true = rectLeftH Rr) :
    let res := mergeInner Rl ws Rr
    rectValid res.1 ∧
    rectSize res.1 = rectSize Rl + rectSize Rr ∧
    rectLeftH res.1 = rectLeftH Rl ∧
    res.2 < (rectNumBlocks res.1 - 1) + rectLT2 res.1 ∧
    splitInner res.1 res.2 = (Rl, ws, Rr) := by
  induction ws generalizing Rl with
  | nil =>
    have hlh := rectLeftH_pos Rr
    simp at ht; omega
  | cons b ws' ih =>
    cases b with
    | true =>
      simp only [mergeInner]
      have hf' : ws'.count false = rectRightH Rl - 1 := by simpa using hf
      have ht' : ws'.count true = rectLeftH Rr - 1 := by simp at ht; omega
      have hV := concatRect_valid Rl ws' Rr hVl hVr hf' ht'
      have hsz := concatRect_size Rl ws' Rr
      have hlh := concatRect_leftH Rl ws' Rr
      have hnb := concatRect_numBlocks Rl ws' Rr
      have hbl := rectNumBlocks_pos Rl
      have hbr := rectNumBlocks_pos Rr
      refine ⟨hV, hsz, hlh, ?_, ?_⟩
      · omega
      · have hnotlt : ¬ (rectLT2 (concatRect Rl ws' Rr) + (rectNumBlocks Rr - 1) < rectLT2 (concatRect Rl ws' Rr)) := by omega
        unfold splitInner; simp only [hnotlt, ↓reduceIte]
        have hidx : rectLT2 (concatRect Rl ws' Rr) + (rectNumBlocks Rr - 1) - rectLT2 (concatRect Rl ws' Rr) + 1 = rectNumBlocks Rr := by omega
        rw [hidx, splitRight_concatRect]
    | false =>
      have hrh2 : 2 ≤ rectRightH Rl := by simp at hf; omega
      cases Rl with
      | leaf => simp [rectRightH] at hrh2
      | snocLeaf _ _ => simp [rectRightH] at hrh2
      | cap Rl' =>
        have hf' : ws'.count false = rectRightH Rl' - 1 := by
          have := rectRightH_pos Rl'
          simp [rectRightH] at hf; omega
        have ht' : ws'.count true = rectLeftH Rr := by simpa using ht
        rcases ih Rl' hVl hf' ht' with ⟨h1, h2, h3, h4, h5⟩
        simp only [mergeInner]
        have hlt : (mergeInner Rl' ws' Rr).2 < rectLT2 (Rect.cap (mergeInner Rl' ws' Rr).1) := by
          simpa [rectLT2] using h4
        refine ⟨h1, ?_, ?_, ?_, ?_⟩
        · simp [rectSize]; omega
        · simp [rectLeftH, h3]
        · simp [rectNumBlocks, rectLT2]; omega
        · simp only [splitInner, hlt, ↓reduceIte, h5]
      | snocCap R1 w Rl' =>
        rcases hVl with ⟨hV1, hVl', hfw, htw⟩
        have hf' : ws'.count false = rectRightH Rl' - 1 := by
          have := rectRightH_pos Rl'
          simp [rectRightH] at hf; omega
        have ht' : ws'.count true = rectLeftH Rr := by simpa using ht
        rcases ih Rl' hVl' hf' ht' with ⟨h1, h2, h3, h4, h5⟩
        simp only [mergeInner]
        have hlt : (mergeInner Rl' ws' Rr).2 < rectLT2 (Rect.snocCap R1 w (mergeInner Rl' ws' Rr).1) := by
          simpa [rectLT2] using h4
        refine ⟨⟨hV1, h1, hfw, by rw [h3]; exact htw⟩, ?_, ?_, ?_, ?_⟩
        · simp [rectSize]; omega
        · simp [rectLeftH]
        · simp [rectNumBlocks, rectLT2]; omega
        · simp only [splitInner, hlt, ↓reduceIte, h5]

private lemma mergeInner_splitInner (R : Rect) (hV : rectValid R) (i : ℕ)
    (hi : i < (rectNumBlocks R - 1) + rectLT2 R) :
    let res := splitInner R i
    mergeInner res.1 res.2.1 res.2.2 = (R, i) := by
  induction R with
  | leaf => simp [rectNumBlocks, rectLT2] at hi
  | snocLeaf R1 w _ =>
    have hlt : ¬ i < rectLT2 (Rect.snocLeaf R1 w) := by simp [rectLT2]
    unfold splitInner; simp only [hlt, ↓reduceIte]; simp only [rectLT2, Nat.sub_zero, mergeInner]
    have ht1 : 1 ≤ i + 1 := by omega
    have ht2 : i + 1 < rectNumBlocks (Rect.snocLeaf R1 w) := by
      have := rectNumBlocks_pos R1; simp [rectNumBlocks, rectLT2] at hi ⊢; omega
    have hs := splitRight_spec (.snocLeaf R1 w) hV (i + 1) ht1 ht2
    rcases hs with ⟨_, _, _, _, _, _, h7, _, _, _, h11⟩
    rw [h11, h7]
    simp [rectLT2]
  | cap R1 ih =>
    have hlt : i < rectLT2 (Rect.cap R1) := by simpa [rectNumBlocks, rectLT2] using hi
    have hi1 : i < (rectNumBlocks R1 - 1) + rectLT2 R1 := by simpa [rectLT2] using hlt
    simp only [splitInner, hlt, ↓reduceIte, mergeInner]
    rw [ih hV hi1]
  | snocCap R1 w R2 _ ih2 =>
    rcases hV with ⟨hV1, hV2, hf, ht⟩
    by_cases hlt : i < rectLT2 (Rect.snocCap R1 w R2)
    · have hi2 : i < (rectNumBlocks R2 - 1) + rectLT2 R2 := by simpa [rectLT2] using hlt
      simp only [splitInner, hlt, ↓reduceIte, mergeInner]
      rw [ih2 hV2 hi2]
    · simp only [splitInner, hlt, ↓reduceIte, mergeInner]
      have ht1 : 1 ≤ i - rectLT2 (Rect.snocCap R1 w R2) + 1 := by omega
      have ht2 : i - rectLT2 (Rect.snocCap R1 w R2) + 1 < rectNumBlocks (Rect.snocCap R1 w R2) := by
        have := rectNumBlocks_pos R1; simp [rectNumBlocks] at hi ⊢; omega
      have hs := splitRight_spec (.snocCap R1 w R2) ⟨hV1, hV2, hf, ht⟩ (i - rectLT2 (Rect.snocCap R1 w R2) + 1) ht1 ht2
      rcases hs with ⟨_, _, _, _, _, _, h7, _, _, _, h11⟩
      rw [h11, h7]
      congr 1; omega

-- T2 insertion and deletion operations on Rect
private def ins2Star3 (R : Rect) : Rect :=
  .snocLeaf R (List.replicate (rectRightH R - 1) false)

private def ins2Star1 (R : Rect) (j : ℕ) : Rect :=
  if j = 0 then .cap R
  else
    let res := splitRight R (rectNumBlocks R - j)
    .snocCap res.1 (true :: res.2.1) res.2.2

private def ins2Star2 (R : Rect) (i : ℕ) : Rect :=
  match R with
  | .cap Rp =>
    let res := splitInner Rp i
    .snocCap (.cap res.1) (false :: res.2.1) res.2.2
  | .snocCap R1 w R2 =>
    let res := splitInner R2 i
    .snocCap (.snocCap R1 w res.1) (false :: res.2.1) res.2.2
  | _ => R

private def del2 : Rect → Rect × ℕ × ℕ
  | .cap Rp => (Rp, 1, 0)
  | .snocLeaf R1 _ => (R1, 0, 0)
  | .snocCap R1 (true :: wm) R2 => (concatRect R1 wm R2, 1, rectNumBlocks R1)
  | .snocCap (.cap Rl) (false :: ws) R2 =>
    let (Rp, i) := mergeInner Rl ws R2
    (.cap Rp, 2, i)
  | .snocCap (.snocCap A wA Rl) (false :: ws) R2 =>
    let (Rp, i) := mergeInner Rl ws R2
    (.snocCap A wA Rp, 2, i)
  | R => (R, 0, 0)

private lemma ins2Star3_spec (R : Rect) (hV : rectValid R) :
    rectValid (ins2Star3 R) ∧
    rectSize (ins2Star3 R) = rectSize R + 1 ∧
    rectNumBlocks (ins2Star3 R) = rectNumBlocks R + 1 ∧
    rectLT2 (ins2Star3 R) = 0 ∧
    del2 (ins2Star3 R) = (R, 0, 0) := by
  refine ⟨⟨hV, by simp, by simp [List.count_replicate]⟩, rfl, rfl, rfl, rfl⟩

private lemma ins2Star1_spec (R : Rect) (hV : rectValid R) (j : ℕ) (hj : j < rectNumBlocks R) :
    rectValid (ins2Star1 R j) ∧
    rectSize (ins2Star1 R j) = rectSize R + 1 ∧
    rectNumBlocks (ins2Star1 R j) = j + 1 ∧
    rectLT2 (ins2Star1 R j) = rectNumBlocks R + rectLT2 R - (j + 1) ∧
    del2 (ins2Star1 R j) = (R, 1, j) := by
  by_cases hj0 : j = 0
  · subst hj0
    have hb := rectNumBlocks_pos R
    refine ⟨hV, rfl, rfl, ?_, rfl⟩
    simp [ins2Star1, rectLT2]; omega
  · simp only [ins2Star1, hj0, ↓reduceIte]
    have ht1 : 1 ≤ rectNumBlocks R - j := by omega
    have ht2 : rectNumBlocks R - j < rectNumBlocks R := by omega
    have hs := splitRight_spec R hV (rectNumBlocks R - j) ht1 ht2
    rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hlh := rectLeftH_pos (splitRight R (rectNumBlocks R - j)).2.2
    refine ⟨⟨h1, h2, by simp [h3], by simp [h4]; omega⟩, ?_, ?_, ?_, ?_⟩
    · simp only [rectSize]; omega
    · simp only [rectNumBlocks, h6]; omega
    · simp only [rectLT2, h7, h10]; omega
    · simp only [del2, h11, h6]; congr 1; congr 1; omega

private lemma ins2Star2_spec (R : Rect) (hV : rectValid R) (i : ℕ) (hi : i < rectLT2 R) :
    rectValid (ins2Star2 R i) ∧
    rectSize (ins2Star2 R i) = rectSize R + 1 ∧
    rectNumBlocks (ins2Star2 R i) = rectNumBlocks R + 1 ∧
    rectLT2 (ins2Star2 R i) = i ∧
    del2 (ins2Star2 R i) = (R, 2, i) := by
  cases R with
  | leaf => simp [rectLT2] at hi
  | snocLeaf _ _ => simp [rectLT2] at hi
  | cap Rp =>
    have hi' : i < (rectNumBlocks Rp - 1) + rectLT2 Rp := by simpa [rectLT2] using hi
    rcases splitInner_spec Rp hV i hi' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hrh := rectRightH_pos (splitInner Rp i).1
    have hm := mergeInner_splitInner Rp hV i hi'
    refine ⟨⟨h1, h2, by simp [rectRightH, h3]; omega, by simp [h4]⟩, ?_, ?_, ?_, ?_⟩
    · simp only [ins2Star2, rectSize]; omega
    · simp [ins2Star2, rectNumBlocks]
    · simp [ins2Star2, rectLT2, h7]
    · simp only [ins2Star2, del2, hm]
  | snocCap R1 w R2 =>
    rcases hV with ⟨hV1, hV2, hf, ht⟩
    have hi' : i < (rectNumBlocks R2 - 1) + rectLT2 R2 := by simpa [rectLT2] using hi
    rcases splitInner_spec R2 hV2 i hi' with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hrh := rectRightH_pos (splitInner R2 i).1
    have hm := mergeInner_splitInner R2 hV2 i hi'
    refine ⟨⟨⟨hV1, h1, hf, by rw [h6]; exact ht⟩, h2, by simp [rectRightH, h3]; omega, by simp [h4]⟩, ?_, ?_, ?_, ?_⟩
    · simp only [ins2Star2, rectSize]; omega
    · simp [ins2Star2, rectNumBlocks]
    · simp [ins2Star2, rectLT2, h7]
    · simp only [ins2Star2, del2, hm]

private lemma del2_spec (R : Rect) (hV : rectValid R) (hsz : 2 ≤ rectSize R) :
    let res := del2 R
    rectValid res.1 ∧
    rectSize res.1 + 1 = rectSize R ∧
    (res.2.1 = 0 ∧ ins2Star3 res.1 = R ∨
     res.2.1 = 1 ∧ res.2.2 < rectNumBlocks res.1 ∧ ins2Star1 res.1 res.2.2 = R ∨
     res.2.1 = 2 ∧ res.2.2 < rectLT2 res.1 ∧ ins2Star2 res.1 res.2.2 = R) := by
  cases R with
  | leaf => simp [rectSize] at hsz
  | cap Rp =>
    refine ⟨hV, by simp [del2, rectSize], Or.inr (Or.inl ⟨rfl, rectNumBlocks_pos Rp, by simp [del2, ins2Star1]⟩)⟩
  | snocLeaf R1 w =>
    rcases hV with ⟨hV1, hf, ht⟩
    have hw : w = List.replicate (rectRightH R1 - 1) false :=
      (list_eq_replicate_false_of_count_true_zero w ht).trans (by rw [hf])
    refine ⟨hV1, by simp [del2, rectSize], Or.inl ⟨rfl, by simp [del2, ins2Star3, hw]⟩⟩
  | snocCap R1 w R2 =>
    rcases hV with ⟨hV1, hV2, hf, ht⟩
    cases w with
    | nil =>
      have hlh := rectLeftH_pos R2
      simp at ht; omega
    | cons b ws =>
      cases b with
      | true =>
        have hf' : ws.count false = rectRightH R1 - 1 := by simpa using hf
        have ht' : ws.count true = rectLeftH R2 - 1 := by simp at ht; omega
        have hVc := concatRect_valid R1 ws R2 hV1 hV2 hf' ht'
        have hszc := concatRect_size R1 ws R2
        have hnbc := concatRect_numBlocks R1 ws R2
        have hb1 := rectNumBlocks_pos R1
        have hb2 := rectNumBlocks_pos R2
        refine ⟨hVc, by simp [del2, rectSize]; omega, Or.inr (Or.inl ⟨rfl, by simp [del2]; omega, ?_⟩)⟩
        simp only [del2, ins2Star1]
        have hne : rectNumBlocks R1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hsub : rectNumBlocks (concatRect R1 ws R2) - rectNumBlocks R1 = rectNumBlocks R2 := by omega
        rw [hsub, splitRight_concatRect]
      | false =>
        have hrh2 : 2 ≤ rectRightH R1 := by simp at hf; omega
        cases R1 with
        | leaf => simp [rectRightH] at hrh2
        | snocLeaf _ _ => simp [rectRightH] at hrh2
        | cap Rl =>
          have hf' : ws.count false = rectRightH Rl - 1 := by
            have := rectRightH_pos Rl
            simp [rectRightH] at hf; omega
          have ht' : ws.count true = rectLeftH R2 := by simpa using ht
          rcases mergeInner_spec ws Rl R2 hV1 hV2 hf' ht' with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, by simp [del2, rectSize]; omega, Or.inr (Or.inr ⟨rfl, by simpa [del2, rectLT2] using h4, ?_⟩)⟩
          simp only [del2, ins2Star2, h5]
        | snocCap A wA Rl =>
          rcases hV1 with ⟨hVA, hVl, hfwA, htwA⟩
          have hf' : ws.count false = rectRightH Rl - 1 := by
            have := rectRightH_pos Rl
            simp [rectRightH] at hf; omega
          have ht' : ws.count true = rectLeftH R2 := by simpa using ht
          rcases mergeInner_spec ws Rl R2 hVl hV2 hf' ht' with ⟨h1, h2, h3, h4, h5⟩
          refine ⟨⟨hVA, h1, hfwA, by rw [h3]; exact htwA⟩, by simp [del2, rectSize]; omega,
            Or.inr (Or.inr ⟨rfl, by simpa [del2, rectLT2] using h4, ?_⟩)⟩
          simp only [del2, ins2Star2, h5]

private def rectLbl2 (n : ℕ) (x : RectSet n) : ℕ × ℕ :=
  (rectNumBlocks x.1, rectLT2 x.1)

private def rectStep2To (n : ℕ)
    (p : Σ x : RectSet n, T2Child (rectLbl2 n x).1 (rectLbl2 n x).2) :
    RectSet (n + 1) :=
  match p with
  | ⟨x, Sum.inl ()⟩ =>
    ⟨ins2Star3 x.1, (ins2Star3_spec x.1 x.2.1).1, by rw [(ins2Star3_spec x.1 x.2.1).2.1, x.2.2]⟩
  | ⟨x, Sum.inr (Sum.inl j)⟩ =>
    ⟨ins2Star1 x.1 j.val, (ins2Star1_spec x.1 x.2.1 j.val j.isLt).1,
      by rw [(ins2Star1_spec x.1 x.2.1 j.val j.isLt).2.1, x.2.2]⟩
  | ⟨x, Sum.inr (Sum.inr i)⟩ =>
    ⟨ins2Star2 x.1 i.val, (ins2Star2_spec x.1 x.2.1 i.val i.isLt).1,
      by rw [(ins2Star2_spec x.1 x.2.1 i.val i.isLt).2.1, x.2.2]⟩

private def rectStep2Inv (n : ℕ) (y : RectSet (n + 1)) :
    Σ x : RectSet n, T2Child (rectLbl2 n x).1 (rectLbl2 n x).2 :=
  let hds := del2_spec y.1 y.2.1 (by have := y.2.2; omega)
  let x : RectSet n := ⟨(del2 y.1).1, hds.1, by have := y.2.2; have := hds.2.1; omega⟩
  match htag : (del2 y.1).2.1 with
  | 0 => ⟨x, Sum.inl ()⟩
  | 1 => ⟨x, Sum.inr (Sum.inl ⟨(del2 y.1).2.2, by
      rcases hds.2.2 with ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨h2, _⟩
      · omega
      · exact hlt
      · omega⟩)⟩
  | k + 2 => ⟨x, Sum.inr (Sum.inr ⟨(del2 y.1).2.2, by
      rcases hds.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hlt, _⟩
      · omega
      · omega
      · exact hlt⟩)⟩

private lemma t2_inl_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b') :
    (Sum.inl () : T2Child a b) ≍ (Sum.inl () : T2Child a' b') := by
  subst ha hb; rfl

private lemma t2_inr_inl_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (x : Fin a) (y : Fin a') (hx : x.val = y.val) :
    (Sum.inr (Sum.inl x) : T2Child a b) ≍ (Sum.inr (Sum.inl y) : T2Child a' b') := by
  subst ha hb; exact heq_of_eq (congrArg (fun z => Sum.inr (Sum.inl z)) (Fin.ext hx))

private lemma t2_inr_inr_heq {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (x : Fin b) (y : Fin b') (hx : x.val = y.val) :
    (Sum.inr (Sum.inr x) : T2Child a b) ≍ (Sum.inr (Sum.inr y) : T2Child a' b') := by
  subst ha hb; exact heq_of_eq (congrArg (fun z => Sum.inr (Sum.inr z)) (Fin.ext hx))

private def rectStep2 (n : ℕ) :
    RectSet (n + 1) ≃ Σ x : RectSet n, T2Child (rectLbl2 n x).1 (rectLbl2 n x).2 where
  toFun := rectStep2Inv n
  invFun := rectStep2To n
  left_inv y := by
    have hds := del2_spec y.1 y.2.1 (by have := y.2.2; omega)
    dsimp only [rectStep2Inv]
    split <;> rename_i htag
    · rcases hds.2.2 with ⟨_, hEq⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Subtype.ext hEq
      · omega
      · omega
    · rcases hds.2.2 with ⟨h0, _⟩ | ⟨_, _, hEq⟩ | ⟨h2, _⟩
      · omega
      · exact Subtype.ext hEq
      · omega
    · rcases hds.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hEq⟩
      · omega
      · omega
      · exact Subtype.ext hEq
  right_inv p := by
    rcases p with ⟨x, c⟩
    cases c with
    | inl u =>
      cases u
      have hd := (ins2Star3_spec x.1 x.2.1).2.2.2.2
      have h1 : (del2 (ins2Star3 x.1)).1 = x.1 := by rw [hd]
      have h2 : (del2 (ins2Star3 x.1)).2.1 = 0 := by rw [hd]
      dsimp only [rectStep2Inv, rectStep2To]
      split <;> rename_i htag
      · exact Sigma.ext (Subtype.ext h1) (t2_inl_heq (congrArg rectNumBlocks h1) (congrArg rectLT2 h1))
      · omega
      · omega
    | inr c2 =>
      cases c2 with
      | inl j =>
        have hd := (ins2Star1_spec x.1 x.2.1 j.val j.isLt).2.2.2.2
        have h1 : (del2 (ins2Star1 x.1 j.val)).1 = x.1 := by rw [hd]
        have h2 : (del2 (ins2Star1 x.1 j.val)).2.1 = 1 := by rw [hd]
        have h3 : (del2 (ins2Star1 x.1 j.val)).2.2 = j.val := by rw [hd]
        dsimp only [rectStep2Inv, rectStep2To]
        split <;> rename_i htag
        · omega
        · exact Sigma.ext (Subtype.ext h1)
            (t2_inr_inl_heq (congrArg rectNumBlocks h1) (congrArg rectLT2 h1) _ _ h3)
        · omega
      | inr i =>
        have hd := (ins2Star2_spec x.1 x.2.1 i.val i.isLt).2.2.2.2
        have h1 : (del2 (ins2Star2 x.1 i.val)).1 = x.1 := by rw [hd]
        have h2 : (del2 (ins2Star2 x.1 i.val)).2.1 = 2 := by rw [hd]
        have h3 : (del2 (ins2Star2 x.1 i.val)).2.2 = i.val := by rw [hd]
        dsimp only [rectStep2Inv, rectStep2To]
        split <;> rename_i htag
        · omega
        · omega
        · exact Sigma.ext (Subtype.ext h1)
            (t2_inr_inr_heq (congrArg rectNumBlocks h1) (congrArg rectLT2 h1) _ _ h3)

private def equivRectT2 (n : ℕ) : RectSet n ≃ (T2Layer n).1 :=
  (equivOfGenTree T2Child t2Next RectSet rectLbl2
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨Rect.leaf, trivial, rfl⟩
      left_inv := fun ⟨R, _, hS⟩ => Subtype.ext ((rectSize_eq_one_iff R).mp hS).symm
      right_inv := fun _ => rfl }
    (fun ⟨R, _, hS⟩ => by
      have h := (rectSize_eq_one_iff R).mp hS
      simp [rectLbl2, h, rectNumBlocks, rectLT2])
    rectStep2
    (fun n x c => by
      cases c with
      | inl u =>
        cases u
        have h := ins2Star3_spec x.1 x.2.1
        exact Prod.ext h.2.2.1 h.2.2.2.1
      | inr c2 =>
        cases c2 with
        | inl j =>
          have h := ins2Star1_spec x.1 x.2.1 j.val j.isLt
          exact Prod.ext h.2.2.1 h.2.2.2.1
        | inr i =>
          have h := ins2Star2_spec x.1 x.2.1 i.val i.isLt
          exact Prod.ext h.2.2.1 h.2.2.2.1)
    n).1

private def equivT2T1 (n : ℕ) : (T2Layer n).1 ≃ (T1Layer n).1 :=
  (equivRectT2 n).symm.trans (equivRectT1 n).1

-- ============================================================================
-- Part 6: Inversion Sequences A and B via Generating Trees T2 and T1
-- ============================================================================

private abbrev InvSeq (n : ℕ) : Type := (i : Fin (n + 1)) → Fin (i.val + 1)

private def MatchesPat (n : ℕ) (s : InvSeq n) (pat : Fin 3 → ℕ)
    (pos : Fin 3 → Fin (n + 1)) : Prop :=
  StrictMono pos ∧
    ∀ a b : Fin 3,
      (((s (pos a)).val < (s (pos b)).val) ↔ pat a < pat b) ∧
      (((s (pos a)).val = (s (pos b)).val) ↔ pat a = pat b)

private def AvoidsAProp (n : ℕ) (s : InvSeq n) : Prop :=
  ∀ i j k : Fin (n + 1), i < j → j < k →
    ¬ ((s i).val < (s j).val ∧ (s k).val = (s i).val) ∧
    ¬ ((s i).val = (s j).val ∧ (s k).val < (s i).val) ∧
    ¬ ((s j).val < (s i).val ∧ (s j).val ≤ (s k).val ∧ (s k).val < (s i).val)

private def AvoidsBProp (n : ℕ) (s : InvSeq n) : Prop :=
  ∀ i j k : Fin (n + 1), i < j → j < k →
    ¬ ((s i).val < (s j).val ∧ (s k).val ≤ (s i).val) ∧
    ¬ ((s j).val < (s i).val ∧ (s j).val < (s k).val ∧ (s k).val ≤ (s i).val)

private lemma strictMono_fin3_iff {α : Type*} [Preorder α] (f : Fin 3 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by
  constructor
  · intro h; exact ⟨h (by decide : (0 : Fin 3) < 1), h (by decide : (1 : Fin 3) < 2)⟩
  · rintro ⟨h01, h12⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all [lt_trans h01 h12]

private lemma avoidsA_iff_target (n : ℕ) (s : InvSeq n) :
    (∀ pat ∈ (![0, 1, 0] :: ![1, 0, 0] :: ![1, 1, 0] :: ![2, 0, 1] :: ([] : List (Fin 3 → ℕ))),
      ¬ ∃ pos : Fin 3 → Fin (n + 1), MatchesPat n s pat pos) ↔ AvoidsAProp n s := by
  constructor
  · intro h i j k hij hjk
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      apply h ![0, 1, 0] (by simp)
      refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
    · rintro ⟨h1, h2⟩
      apply h ![1, 1, 0] (by simp)
      refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h2 with heq | hlt
      · apply h ![1, 0, 0] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
      · apply h ![2, 0, 1] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
  · intro h pat hpat ⟨pos, hmono, hcmp⟩
    have h01 : pos 0 < pos 1 := (strictMono_fin3_iff pos).mp hmono |>.1
    have h12 : pos 1 < pos 2 := (strictMono_fin3_iff pos).mp hmono |>.2
    have hA := h (pos 0) (pos 1) (pos 2) h01 h12
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl
    · have h01' := (hcmp 0 1).1.mpr (by decide)
      have h02' := (hcmp 0 2).2.mpr (by decide)
      exact hA.1 ⟨h01', h02'.symm⟩
    · have h10' := (hcmp 1 0).1.mpr (by decide)
      have h12' := (hcmp 1 2).2.mpr (by decide)
      exact hA.2.2 ⟨h10', by omega, by omega⟩
    · have h01' := (hcmp 0 1).2.mpr (by decide)
      have h20' := (hcmp 2 0).1.mpr (by decide)
      exact hA.2.1 ⟨h01', h20'⟩
    · have h12' := (hcmp 1 2).1.mpr (by decide)
      have h20' := (hcmp 2 0).1.mpr (by decide)
      exact hA.2.2 ⟨by omega, by omega, h20'⟩

private lemma avoidsB_iff_target (n : ℕ) (s : InvSeq n) :
    (∀ pat ∈ (![0, 1, 0] :: ![1, 0, 1] :: ![1, 2, 0] :: ![2, 0, 1] :: ([] : List (Fin 3 → ℕ))),
      ¬ ∃ pos : Fin 3 → Fin (n + 1), MatchesPat n s pat pos) ↔ AvoidsBProp n s := by
  constructor
  · intro h i j k hij hjk
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with heq | hlt
      · apply h ![0, 1, 0] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
      · apply h ![1, 2, 0] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h3 with heq | hlt
      · apply h ![1, 0, 1] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
      · apply h ![2, 0, 1] (by simp)
        refine ⟨![i, j, k], (strictMono_fin3_iff _).mpr ⟨hij, hjk⟩, ?_⟩
        intro a b; fin_cases a <;> fin_cases b <;> simp <;> omega
  · intro h pat hpat ⟨pos, hmono, hcmp⟩
    have h01 : pos 0 < pos 1 := (strictMono_fin3_iff pos).mp hmono |>.1
    have h12 : pos 1 < pos 2 := (strictMono_fin3_iff pos).mp hmono |>.2
    have hB := h (pos 0) (pos 1) (pos 2) h01 h12
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl
    · have h01' := (hcmp 0 1).1.mpr (by decide)
      have h02' := (hcmp 0 2).2.mpr (by decide)
      exact hB.1 ⟨h01', by omega⟩
    · have h10' := (hcmp 1 0).1.mpr (by decide)
      have h02' := (hcmp 0 2).2.mpr (by decide)
      exact hB.2 ⟨h10', by omega, by omega⟩
    · have h01' := (hcmp 0 1).1.mpr (by decide)
      have h20' := (hcmp 2 0).1.mpr (by decide)
      exact hB.1 ⟨h01', by omega⟩
    · have h12' := (hcmp 1 2).1.mpr (by decide)
      have h20' := (hcmp 2 0).1.mpr (by decide)
      exact hB.2 ⟨by omega, h12', by omega⟩

-- Shared helpers on InvSeq: front, snoc, max, and Finset order-embedding cardinality
private def initSeq {n : ℕ} (s : InvSeq (n + 1)) : InvSeq n :=
  fun i => s i.castSucc

private def snocSeq {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) : InvSeq (n + 1) :=
  Fin.lastCases (motive := fun i : Fin (n + 2) => Fin (i.val + 1)) v (fun i => s i)

private lemma snocSeq_castSucc {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) (i : Fin (n + 1)) :
    snocSeq s v i.castSucc = s i := by
  simp [snocSeq]

private lemma snocSeq_last {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) :
    snocSeq s v (Fin.last (n + 1)) = v := by
  simp [snocSeq]

private lemma initSeq_snocSeq {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) :
    initSeq (snocSeq s v) = s := by
  funext i; exact snocSeq_castSucc s v i

private lemma snocSeq_initSeq {n : ℕ} (s : InvSeq (n + 1)) :
    snocSeq (initSeq s) (s (Fin.last (n + 1))) = s := by
  funext i
  cases i using Fin.lastCases with
  | last => exact snocSeq_last (initSeq s) (s (Fin.last (n + 1)))
  | cast j => exact snocSeq_castSucc (initSeq s) (s (Fin.last (n + 1))) j

private def seqMax {n : ℕ} (s : InvSeq n) : ℕ :=
  Finset.univ.sup (fun i : Fin (n + 1) => (s i).val)

private lemma le_seqMax {n : ℕ} (s : InvSeq n) (i : Fin (n + 1)) :
    (s i).val ≤ seqMax s :=
  Finset.le_sup (f := fun i : Fin (n + 1) => (s i).val) (Finset.mem_univ i)

private lemma seqMax_le {n : ℕ} (s : InvSeq n) : seqMax s ≤ n := by
  refine Finset.sup_le fun i _ => ?_
  have h1 := (s i).isLt
  have h2 := i.isLt
  omega

private lemma exists_eq_seqMax {n : ℕ} (s : InvSeq n) :
    ∃ i : Fin (n + 1), (s i).val = seqMax s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin (n + 1) => (s i).val)
  exact ⟨i, hi.symm⟩

private lemma seqMax_snoc {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) :
    seqMax (snocSeq s v) = max (seqMax s) v.val := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    cases i using Fin.lastCases with
    | last => rw [snocSeq_last]; exact le_max_right _ _
    | cast j => rw [snocSeq_castSucc]; exact le_trans (le_seqMax s j) (le_max_left _ _)
  · refine max_le ?_ ?_
    · obtain ⟨i, hi⟩ := exists_eq_seqMax s
      have h := le_seqMax (snocSeq s v) i.castSucc
      rwa [snocSeq_castSucc, hi] at h
    · have h := le_seqMax (snocSeq s v) (Fin.last (n + 1))
      rwa [snocSeq_last] at h

private lemma finset_filter_lt_orderEmbOfFin_card (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl i)).card = i.val := by
  have hbij : Finset.image (S.orderEmbOfFin rfl) (Finset.univ.filter (fun j : Fin S.card => j < i)) =
      S.filter (· < S.orderEmbOfFin rfl i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl j, (S.orderEmbOfFin rfl).strictMono hj⟩
    · rintro ⟨hx, hlt⟩
      have hx' : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      exact ⟨j, (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
  have : Finset.univ.filter (fun j : Fin S.card => j < i) = Finset.Iio i := by
    ext j; simp
  rw [this, Fin.card_Iio]

-- ============================================================================
-- Part 6A: AvoidsA n ≃ (T2Layer n).1
-- ============================================================================

private abbrev AvoidsA (n : ℕ) : Type := { s : InvSeq n // AvoidsAProp n s }

private def extA {n : ℕ} (s : InvSeq n) (v : ℕ) : Prop :=
  ∀ i j : Fin (n + 1), i < j →
    ¬ ((s i).val < (s j).val ∧ v = (s i).val) ∧
    ¬ ((s i).val = (s j).val ∧ v < (s i).val) ∧
    ¬ ((s j).val < (s i).val ∧ (s j).val ≤ v ∧ v < (s i).val)

private instance decExtA {n : ℕ} (s : InvSeq n) (v : ℕ) : Decidable (extA s v) := by
  unfold extA; infer_instance

private lemma avoidsA_snoc_iff {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) :
    AvoidsAProp (n + 1) (snocSeq s v) ↔ AvoidsAProp n s ∧ extA s v.val := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk => ?_, fun i j hij => ?_⟩
    · have := h i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjk)
      simpa [snocSeq_castSucc] using this
    · have := h i.castSucc j.castSucc (Fin.last (n + 1))
        (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_last j)
      simpa [snocSeq_castSucc, snocSeq_last] using this
  · rintro ⟨hs, he⟩ i j k hij hjk
    cases k using Fin.lastCases with
    | last =>
      have hi : i < Fin.last (n + 1) := lt_trans hij hjk
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hjk)
      have h' := he i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      simpa [snocSeq_castSucc, snocSeq_last] using h'
    | cast k' =>
      have hj : j < Fin.last (n + 1) := lt_trans hjk (Fin.castSucc_lt_last k')
      have hi : i < Fin.last (n + 1) := lt_trans hij hj
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hj)
      have h' := hs i' j' k' (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hjk)
      simpa [snocSeq_castSucc] using h'

private def belowA {n : ℕ} (s : InvSeq n) : Finset ℕ :=
  (Finset.range (seqMax s)).filter (extA s)

private lemma extA_of_ge_seqMax {n : ℕ} (s : InvSeq n) {v : ℕ} (hv : seqMax s ≤ v) :
    extA s v := by
  intro i j _
  have hi := le_seqMax s i
  have hj := le_seqMax s j
  refine ⟨by omega, by omega, by omega⟩

private lemma ne_of_mem_belowA {n : ℕ} (s : InvSeq n) {v : ℕ} (hv : v ∈ belowA s)
    (i : Fin (n + 1)) : (s i).val ≠ v := by
  simp only [belowA, Finset.mem_filter, Finset.mem_range] at hv
  rcases hv with ⟨hlt, he⟩
  obtain ⟨m, hm⟩ := exists_eq_seqMax s
  intro hEq
  rcases lt_trichotomy i m with him | rfl | hmi
  · exact (he i m him).1 ⟨by omega, hEq.symm⟩
  · omega
  · exact (he m i hmi).2.2 ⟨by omega, by omega, by omega⟩

private lemma belowA_snoc_eq_max {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : v.val = seqMax s) : belowA (snocSeq s v) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [belowA, Finset.mem_filter, Finset.mem_range, seqMax_snoc, hv, max_self] at hw
  obtain ⟨m, hm⟩ := exists_eq_seqMax s
  have hbad := (hw.2 m.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last m)).2.1
  simp only [snocSeq_castSucc, snocSeq_last] at hbad
  exact hbad ⟨by omega, by omega⟩

private lemma belowA_snoc_gt_max {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : seqMax s < v.val) :
    belowA (snocSeq s v) = belowA s ∪ Finset.Ioo (seqMax s) v.val := by
  have hmax : seqMax (snocSeq s v) = v.val := by rw [seqMax_snoc]; omega
  ext w
  simp only [belowA, hmax, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
  constructor
  · rintro ⟨hwv, he⟩
    rcases lt_trichotomy w (seqMax s) with hlt | rfl | hgt
    · left
      refine ⟨hlt, fun i j hij => ?_⟩
      have := he i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      simpa [snocSeq_castSucc] using this
    · obtain ⟨m, hm⟩ := exists_eq_seqMax s
      have hbad := (he m.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last m)).1
      simp only [snocSeq_castSucc, snocSeq_last] at hbad
      exact absurd ⟨by omega, hm.symm⟩ hbad
    · right; exact ⟨hgt, hwv⟩
  · rintro (⟨hlt, he⟩ | ⟨hgt, hwv⟩)
    · refine ⟨by omega, fun i j hij => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
        have hne := ne_of_mem_belowA s (v := w) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, he⟩) i'
        have hle := le_seqMax s i'
        simp only [snocSeq_castSucc, snocSeq_last]
        refine ⟨by omega, by omega, by omega⟩
      | cast j' =>
        have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
        have := he i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
        simpa [snocSeq_castSucc] using this
    · refine ⟨hwv, fun i j hij => ?_⟩
      cases j using Fin.lastCases with
      | last =>
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
        have hle := le_seqMax s i'
        simp only [snocSeq_castSucc, snocSeq_last]
        refine ⟨by omega, by omega, by omega⟩
      | cast j' =>
        have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
        have hi' := le_seqMax s i'
        have hj' := le_seqMax s j'
        simp only [snocSeq_castSucc]
        refine ⟨by omega, by omega, by omega⟩

private lemma belowA_snoc_lt_max {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : v.val ∈ belowA s) :
    belowA (snocSeq s v) = (belowA s).filter (· < v.val) := by
  have hvlt : v.val < seqMax s := (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
  have hmax : seqMax (snocSeq s v) = seqMax s := by rw [seqMax_snoc]; omega
  ext w
  simp only [belowA, hmax, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hwm, he⟩
    have hes : extA s w := fun i j hij => by
      have := he i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      simpa [snocSeq_castSucc] using this
    have hwv : w < v.val := by
      by_contra hge; push Not at hge
      obtain ⟨m, hm⟩ := exists_eq_seqMax s
      have hbad := (he m.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last m)).2.2
      simp only [snocSeq_castSucc, snocSeq_last] at hbad
      exact hbad ⟨by omega, hge, by omega⟩
    exact ⟨⟨hwm, hes⟩, hwv⟩
  · rintro ⟨⟨hwm, hes⟩, hwv⟩
    refine ⟨hwm, fun i j hij => ?_⟩
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
      have hnev := ne_of_mem_belowA s hv i'
      have hnew := ne_of_mem_belowA s (v := w) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwm, hes⟩) i'
      simp only [snocSeq_castSucc, snocSeq_last]
      refine ⟨by omega, by omega, by omega⟩
    | cast j' =>
      have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      have := hes i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      simpa [snocSeq_castSucc] using this

private def lblA (n : ℕ) (x : AvoidsA n) : ℕ × ℕ :=
  (n + 1 - seqMax x.1, (belowA x.1).card)

private def stepAToVal {n : ℕ} (x : AvoidsA n)
    (c : T2Child (lblA n x).1 (lblA n x).2) : Fin (n + 2) :=
  match c with
  | Sum.inl () => ⟨seqMax x.1, by have := seqMax_le x.1; omega⟩
  | Sum.inr (Sum.inl j) => ⟨n + 1 - j.val, by omega⟩
  | Sum.inr (Sum.inr i) =>
    ⟨(belowA x.1).orderEmbOfFin rfl i, by
      have hm := Finset.orderEmbOfFin_mem (belowA x.1) rfl i
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hle := seqMax_le x.1
      omega⟩

private lemma extA_stepAToVal {n : ℕ} (x : AvoidsA n)
    (c : T2Child (lblA n x).1 (lblA n x).2) :
    extA x.1 (stepAToVal x c).val := by
  cases c with
  | inl u =>
    cases u
    exact extA_of_ge_seqMax x.1 (le_refl _)
  | inr c2 =>
    cases c2 with
    | inl j =>
      have hj : j.val < n + 1 - seqMax x.1 := j.isLt
      exact extA_of_ge_seqMax x.1 (by dsimp [stepAToVal]; omega)
    | inr i =>
      have hm := Finset.orderEmbOfFin_mem (belowA x.1) rfl i
      exact (Finset.mem_filter.mp hm).2

private def stepAInv {n : ℕ} (p : Σ x : AvoidsA n, T2Child (lblA n x).1 (lblA n x).2) :
    AvoidsA (n + 1) :=
  ⟨snocSeq p.1.1 (stepAToVal p.1 p.2),
    (avoidsA_snoc_iff p.1.1 _).mpr ⟨p.1.2, extA_stepAToVal p.1 p.2⟩⟩

private noncomputable def stepATo {n : ℕ} (y : AvoidsA (n + 1)) :
    Σ x : AvoidsA n, T2Child (lblA n x).1 (lblA n x).2 :=
  let s := initSeq y.1
  let v := y.1 (Fin.last (n + 1))
  have hs : AvoidsAProp n s ∧ extA s v.val := by
    have h := y.2
    rw [← snocSeq_initSeq y.1] at h
    exact (avoidsA_snoc_iff s v).mp h
  let x : AvoidsA n := ⟨s, hs.1⟩
  if h1 : v.val = seqMax s then
    ⟨x, Sum.inl ()⟩
  else if h2 : seqMax s < v.val then
    ⟨x, Sum.inr (Sum.inl ⟨n + 1 - v.val, by have := v.isLt; simp [lblA, x]; omega⟩)⟩
  else
    have hvmem : v.val ∈ belowA s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs.2⟩
    let i := ((belowA s).orderIsoOfFin rfl).symm ⟨v.val, hvmem⟩
    ⟨x, Sum.inr (Sum.inr i)⟩

private noncomputable def stepA (n : ℕ) :
    AvoidsA (n + 1) ≃ Σ x : AvoidsA n, T2Child (lblA n x).1 (lblA n x).2 where
  toFun := stepATo
  invFun := stepAInv
  left_inv y := by
    unfold stepATo; dsimp only
    split_ifs with h1 h2
    · apply Subtype.ext
      dsimp only [stepAInv, stepAToVal]
      have hv : (⟨seqMax (initSeq y.1), by have := seqMax_le (initSeq y.1); omega⟩ : Fin (n + 2)) =
          y.1 (Fin.last (n + 1)) := Fin.ext h1.symm
      rw [hv, snocSeq_initSeq]
    · apply Subtype.ext
      dsimp only [stepAInv, stepAToVal]
      have hlt : (y.1 (Fin.last (n + 1))).val < n + 2 := by
        have := (y.1 (Fin.last (n + 1))).isLt; simp only [Fin.val_last] at this; exact this
      have hv : (⟨n + 1 - (n + 1 - (y.1 (Fin.last (n + 1))).val), by omega⟩ : Fin (n + 2)) =
          y.1 (Fin.last (n + 1)) := Fin.ext (by dsimp only; omega)
      rw [hv, snocSeq_initSeq]
    · apply Subtype.ext
      dsimp only [stepAInv, stepAToVal]
      have hvmem : (y.1 (Fin.last (n + 1))).val ∈ belowA (initSeq y.1) := by
        have h := y.2
        rw [← snocSeq_initSeq y.1] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ((avoidsA_snoc_iff _ _).mp h).2⟩
      have hval : ((belowA (initSeq y.1)).orderEmbOfFin rfl
          (((belowA (initSeq y.1)).orderIsoOfFin rfl).symm ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩)) =
          (y.1 (Fin.last (n + 1))).val :=
        congrArg Subtype.val (((belowA (initSeq y.1)).orderIsoOfFin rfl).apply_symm_apply
          ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩)
      have hv : (⟨(belowA (initSeq y.1)).orderEmbOfFin rfl
          (((belowA (initSeq y.1)).orderIsoOfFin rfl).symm ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩), by
            have hm := Finset.orderEmbOfFin_mem (belowA (initSeq y.1)) rfl
              (((belowA (initSeq y.1)).orderIsoOfFin rfl).symm ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩)
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            have hle := seqMax_le (initSeq y.1); omega⟩ : Fin (n + 2)) =
          y.1 (Fin.last (n + 1)) := Fin.ext hval
      rw [hv, snocSeq_initSeq]
  right_inv p := by
    rcases p with ⟨x, c⟩
    have hinit : initSeq (snocSeq x.1 (stepAToVal x c)) = x.1 := initSeq_snocSeq _ _
    have hlast : (snocSeq x.1 (stepAToVal x c)) (Fin.last (n + 1)) = stepAToVal x c := snocSeq_last _ _
    dsimp only [stepAInv]
    unfold stepATo; dsimp only
    cases c with
    | inl u =>
      cases u
      split_ifs with h1 h2
      · exact Sigma.ext (Subtype.ext hinit)
          (t2_inl_heq (congrArg (fun s => n + 1 - seqMax s) hinit) (congrArg (fun s => (belowA s).card) hinit))
      · exfalso; apply h1; rw [hinit, hlast]; rfl
      · exfalso; apply h1; rw [hinit, hlast]; rfl
    | inr c2 =>
      cases c2 with
      | inl j =>
        have hj : j.val < n + 1 - seqMax x.1 := j.isLt
        split_ifs with h1 h2
        · exfalso; rw [hinit, hlast] at h1; dsimp [stepAToVal] at h1; omega
        · exact Sigma.ext (Subtype.ext hinit)
            (t2_inr_inl_heq (congrArg (fun s => n + 1 - seqMax s) hinit)
              (congrArg (fun s => (belowA s).card) hinit) _ _ (by dsimp only; rw [hlast]; dsimp [stepAToVal]; omega))
        · exfalso; apply h2; rw [hinit, hlast]; dsimp [stepAToVal]; omega
      | inr i =>
        have hvlt : (stepAToVal x (Sum.inr (Sum.inr i))).val < seqMax x.1 :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (belowA x.1) rfl i)).1
        split_ifs with h1 h2
        · exfalso; rw [hinit, hlast] at h1; omega
        · exfalso; rw [hinit, hlast] at h2; omega
        · refine Sigma.ext (Subtype.ext hinit) ?_
          apply t2_inr_inr_heq (congrArg (fun s => n + 1 - seqMax s) hinit)
            (congrArg (fun s => (belowA s).card) hinit)
          have hsymm : ∀ (s' : InvSeq n) (hs' : s' = x.1) (w : ℕ)
              (hw : w = (belowA x.1).orderEmbOfFin rfl i) (hm : w ∈ belowA s'),
              (((belowA s').orderIsoOfFin rfl).symm ⟨w, hm⟩).val = i.val := by
            intro s' hs' w hw hm
            subst hs' hw
            have : (⟨(belowA x.1).orderEmbOfFin rfl i, hm⟩ : { a // a ∈ belowA x.1 }) =
                (belowA x.1).orderIsoOfFin rfl i := Subtype.ext rfl
            rw [this]
            exact congrArg Fin.val (((belowA x.1).orderIsoOfFin rfl).symm_apply_apply i)
          exact hsymm (initSeq (snocSeq x.1 (stepAToVal x (Sum.inr (Sum.inr i))))) hinit
            ((snocSeq x.1 (stepAToVal x (Sum.inr (Sum.inr i)))) (Fin.last (n + 1))).val
            (congrArg Fin.val hlast) _

private noncomputable def equivAvoidsAT2 (n : ℕ) : AvoidsA n ≃ (T2Layer n).1 :=
  (equivOfGenTree T2Child t2Next AvoidsA lblA
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨fun _ => ⟨0, by omega⟩, fun i j k hij hjk => by omega⟩
      left_inv := fun ⟨s, _⟩ => by
        apply Subtype.ext; funext i
        fin_cases i
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (s 0).isLt)).symm
      right_inv := fun _ => rfl }
    (fun ⟨s, _⟩ => by
      have hmax : seqMax s = 0 := Nat.eq_zero_of_le_zero (seqMax_le s)
      simp [lblA, hmax, belowA])
    stepA
    (fun n x c => by
      cases c with
      | inl u =>
        cases u
        change lblA (n + 1) (stepAInv ⟨x, Sum.inl ()⟩) = t2Next (lblA n x).1 (lblA n x).2 (Sum.inl ())
        have hle := seqMax_le x.1
        have hmax : seqMax (snocSeq x.1 ⟨seqMax x.1, by omega⟩) = seqMax x.1 := by
          rw [seqMax_snoc]; exact max_self _
        have hbel := belowA_snoc_eq_max x.1 ⟨seqMax x.1, by omega⟩ rfl
        simp only [lblA, stepAInv, stepAToVal, t2Next, hmax, hbel, Finset.card_empty]
        exact Prod.ext (by omega) rfl
      | inr c2 =>
        cases c2 with
        | inl j =>
          change lblA (n + 1) (stepAInv ⟨x, Sum.inr (Sum.inl j)⟩) =
            t2Next (lblA n x).1 (lblA n x).2 (Sum.inr (Sum.inl j))
          have hj : j.val < n + 1 - seqMax x.1 := j.isLt
          have hle := seqMax_le x.1
          let v : Fin (n + 2) := ⟨n + 1 - j.val, by omega⟩
          have hgt : seqMax x.1 < v.val := by dsimp [v]; omega
          have hmax : seqMax (snocSeq x.1 v) = v.val := by rw [seqMax_snoc]; omega
          have hbel := belowA_snoc_gt_max x.1 v hgt
          have hdisj : Disjoint (belowA x.1) (Finset.Ioo (seqMax x.1) v.val) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hw1).1
            have h2 := (Finset.mem_Ioo.mp hw2).1
            omega
          simp only [lblA, stepAInv, stepAToVal, t2Next]
          rw [hmax, hbel, Finset.card_union_of_disjoint hdisj, Nat.card_Ioo]
          exact Prod.ext (by dsimp [v]; omega) (by dsimp [v]; omega)
        | inr i =>
          change lblA (n + 1) (stepAInv ⟨x, Sum.inr (Sum.inr i)⟩) =
            t2Next (lblA n x).1 (lblA n x).2 (Sum.inr (Sum.inr i))
          have hm := Finset.orderEmbOfFin_mem (belowA x.1) rfl i
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hle := seqMax_le x.1
          let v : Fin (n + 2) := ⟨(belowA x.1).orderEmbOfFin rfl i, by omega⟩
          have hmax : seqMax (snocSeq x.1 v) = seqMax x.1 := by rw [seqMax_snoc]; dsimp [v]; omega
          have hbel := belowA_snoc_lt_max x.1 v hm
          simp only [lblA, stepAInv, stepAToVal, t2Next]
          rw [hmax, hbel]
          exact Prod.ext (by omega) (finset_filter_lt_orderEmbOfFin_card (belowA x.1) i))
    n).1

-- ============================================================================
-- Part 6B: AvoidsB n ≃ (T1Layer n).1
-- ============================================================================

private abbrev AvoidsB (n : ℕ) : Type := { s : InvSeq n // AvoidsBProp n s }

private def extB {n : ℕ} (s : InvSeq n) (v : ℕ) : Prop :=
  ∀ i j : Fin (n + 1), i < j →
    ¬ ((s i).val < (s j).val ∧ v ≤ (s i).val) ∧
    ¬ ((s j).val < (s i).val ∧ (s j).val < v ∧ v ≤ (s i).val)

private instance decExtB {n : ℕ} (s : InvSeq n) (v : ℕ) : Decidable (extB s v) := by
  unfold extB; infer_instance

private lemma avoidsB_snoc_iff {n : ℕ} (s : InvSeq n) (v : Fin (n + 2)) :
    AvoidsBProp (n + 1) (snocSeq s v) ↔ AvoidsBProp n s ∧ extB s v.val := by
  constructor
  · intro h
    refine ⟨fun i j k hij hjk => ?_, fun i j hij => ?_⟩
    · have := h i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        (Fin.castSucc_lt_castSucc_iff.mpr hjk)
      simpa [snocSeq_castSucc] using this
    · have := h i.castSucc j.castSucc (Fin.last (n + 1))
        (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_last j)
      simpa [snocSeq_castSucc, snocSeq_last] using this
  · rintro ⟨hs, he⟩ i j k hij hjk
    cases k using Fin.lastCases with
    | last =>
      have hi : i < Fin.last (n + 1) := lt_trans hij hjk
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hjk)
      have h' := he i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      simpa [snocSeq_castSucc, snocSeq_last] using h'
    | cast k' =>
      have hj : j < Fin.last (n + 1) := lt_trans hjk (Fin.castSucc_lt_last k')
      have hi : i < Fin.last (n + 1) := lt_trans hij hj
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hj)
      have h' := hs i' j' k' (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hjk)
      simpa [snocSeq_castSucc] using h'

private def belowB {n : ℕ} (s : InvSeq n) : Finset ℕ :=
  (Finset.range (s (Fin.last n)).val).filter (extB s)

private lemma extB_of_gt_seqMax {n : ℕ} (s : InvSeq n) {v : ℕ} (hv : seqMax s < v) :
    extB s v := by
  intro i j _
  have hi := le_seqMax s i
  refine ⟨by omega, by omega⟩

private lemma extB_last {n : ℕ} (s : InvSeq n) (hs : AvoidsBProp n s) :
    extB s (s (Fin.last n)).val := by
  intro i j hij
  by_cases hj : j = Fin.last n
  · subst hj; refine ⟨by omega, by omega⟩
  · exact hs i j (Fin.last n) hij (lt_of_le_of_ne (Fin.le_last j) hj)

private lemma not_extB_between {n : ℕ} (s : InvSeq n) {v : ℕ}
    (h1 : (s (Fin.last n)).val < v) (h2 : v ≤ seqMax s) : ¬ extB s v := by
  intro he
  obtain ⟨m, hm⟩ := exists_eq_seqMax s
  have hml : m < Fin.last n := lt_of_le_of_ne (Fin.le_last m) (by intro h; subst h; omega)
  exact (he m (Fin.last n) hml).2 ⟨by omega, h1, by omega⟩

private lemma belowB_snoc_gt_max {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : seqMax s < v.val) :
    belowB (snocSeq s v) = Finset.Ioo (seqMax s) v.val := by
  ext w
  simp only [belowB, snocSeq_last, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
  constructor
  · rintro ⟨hwv, he⟩
    refine ⟨?_, hwv⟩
    by_contra hle; push Not at hle
    obtain ⟨m, hm⟩ := exists_eq_seqMax s
    have hbad := (he m.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last m)).1
    simp only [snocSeq_castSucc, snocSeq_last] at hbad
    exact hbad ⟨by omega, by omega⟩
  · rintro ⟨hgt, hwv⟩
    refine ⟨hwv, fun i j hij => ?_⟩
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
      have hi' := le_seqMax s i'
      simp only [snocSeq_castSucc, snocSeq_last]
      refine ⟨by omega, by omega⟩
    | cast j' =>
      have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      have hi' := le_seqMax s i'
      simp only [snocSeq_castSucc]
      refine ⟨by omega, by omega⟩

private lemma belowB_snoc_last {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : v.val = (s (Fin.last n)).val) :
    belowB (snocSeq s v) = belowB s := by
  ext w
  simp only [belowB, snocSeq_last, hv, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hwl, he⟩
    refine ⟨hwl, fun i j hij => ?_⟩
    have := he i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    simpa [snocSeq_castSucc] using this
  · rintro ⟨hwl, he⟩
    refine ⟨hwl, fun i j hij => ?_⟩
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
      simp only [snocSeq_castSucc, snocSeq_last, hv]
      by_cases hi : i' = Fin.last n
      · subst hi; refine ⟨by omega, by omega⟩
      · exact he i' (Fin.last n) (lt_of_le_of_ne (Fin.le_last i') hi)
    | cast j' =>
      have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      have := he i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      simpa [snocSeq_castSucc] using this

private lemma belowB_snoc_lt_last {n : ℕ} (s : InvSeq n) (v : Fin (n + 2))
    (hv : v.val ∈ belowB s) :
    belowB (snocSeq s v) = (belowB s).filter (· < v.val) := by
  have hvlt : v.val < (s (Fin.last n)).val := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
  ext w
  simp only [belowB, snocSeq_last, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hwv, he⟩
    refine ⟨⟨by omega, fun i j hij => ?_⟩, hwv⟩
    have := he i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    simpa [snocSeq_castSucc] using this
  · rintro ⟨⟨hwl, he⟩, hwv⟩
    refine ⟨hwv, fun i j hij => ?_⟩
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
      simp only [snocSeq_castSucc, snocSeq_last]
      refine ⟨?_, by omega⟩
      rintro ⟨h1, h2⟩
      have hi : i' < Fin.last n := lt_of_le_of_ne (Fin.le_last i') (by intro h; subst h; omega)
      exact (he i' (Fin.last n) hi).1 ⟨by omega, h2⟩
    | cast j' =>
      have hi : i < Fin.last (n + 1) := lt_trans hij (Fin.castSucc_lt_last j')
      obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hi)
      have := he i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      simpa [snocSeq_castSucc] using this

private def lblB (n : ℕ) (x : AvoidsB n) : ℕ × ℕ :=
  (n + 1 - seqMax x.1, (belowB x.1).card)

private def stepBToVal {n : ℕ} (x : AvoidsB n)
    (c : T1Child (lblB n x).1 (lblB n x).2) : Fin (n + 2) :=
  match c with
  | Sum.inl j => ⟨seqMax x.1 + 1 + j.val, by have := j.isLt; simp [lblB] at this; omega⟩
  | Sum.inr i =>
    if h : i.val < (belowB x.1).card then
      ⟨(belowB x.1).orderEmbOfFin rfl ⟨i.val, h⟩, by
        have hm := Finset.orderEmbOfFin_mem (belowB x.1) rfl ⟨i.val, h⟩
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hle := (x.1 (Fin.last n)).isLt
        omega⟩
    else
      ⟨(x.1 (Fin.last n)).val, by have := (x.1 (Fin.last n)).isLt; omega⟩

private lemma extB_stepBToVal {n : ℕ} (x : AvoidsB n)
    (c : T1Child (lblB n x).1 (lblB n x).2) :
    extB x.1 (stepBToVal x c).val := by
  cases c with
  | inl j =>
    exact extB_of_gt_seqMax x.1 (by dsimp [stepBToVal]; omega)
  | inr i =>
    dsimp only [stepBToVal]
    split_ifs with h
    · have hm := Finset.orderEmbOfFin_mem (belowB x.1) rfl ⟨i.val, h⟩
      exact (Finset.mem_filter.mp hm).2
    · exact extB_last x.1 x.2

private def stepBInv {n : ℕ} (p : Σ x : AvoidsB n, T1Child (lblB n x).1 (lblB n x).2) :
    AvoidsB (n + 1) :=
  ⟨snocSeq p.1.1 (stepBToVal p.1 p.2),
    (avoidsB_snoc_iff p.1.1 _).mpr ⟨p.1.2, extB_stepBToVal p.1 p.2⟩⟩

private noncomputable def stepBTo {n : ℕ} (y : AvoidsB (n + 1)) :
    Σ x : AvoidsB n, T1Child (lblB n x).1 (lblB n x).2 :=
  let s := initSeq y.1
  let v := y.1 (Fin.last (n + 1))
  have hs : AvoidsBProp n s ∧ extB s v.val := by
    have h := y.2
    rw [← snocSeq_initSeq y.1] at h
    exact (avoidsB_snoc_iff s v).mp h
  let x : AvoidsB n := ⟨s, hs.1⟩
  if h1 : seqMax s < v.val then
    ⟨x, Sum.inl ⟨v.val - seqMax s - 1, by have := v.isLt; simp [lblB, x]; omega⟩⟩
  else if h2 : v.val = (s (Fin.last n)).val then
    ⟨x, Sum.inr (Fin.last (belowB s).card)⟩
  else
    have hvlt : v.val < (s (Fin.last n)).val := by
      by_contra hge; push Not at hge
      exact not_extB_between s (by omega) (by omega) hs.2
    have hvmem : v.val ∈ belowB s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt, hs.2⟩
    let i := ((belowB s).orderIsoOfFin rfl).symm ⟨v.val, hvmem⟩
    ⟨x, Sum.inr i.castSucc⟩

private noncomputable def stepB (n : ℕ) :
    AvoidsB (n + 1) ≃ Σ x : AvoidsB n, T1Child (lblB n x).1 (lblB n x).2 where
  toFun := stepBTo
  invFun := stepBInv
  left_inv y := by
    unfold stepBTo; dsimp only
    split_ifs with h1 h2
    · apply Subtype.ext
      dsimp only [stepBInv, stepBToVal]
      have hlt : (y.1 (Fin.last (n + 1))).val < n + 2 := by
        have := (y.1 (Fin.last (n + 1))).isLt; simp only [Fin.val_last] at this; exact this
      have hv : (⟨seqMax (initSeq y.1) + 1 + ((y.1 (Fin.last (n + 1))).val - seqMax (initSeq y.1) - 1),
          by omega⟩ : Fin (n + 2)) = y.1 (Fin.last (n + 1)) := Fin.ext (by dsimp only; omega)
      rw [hv, snocSeq_initSeq]
    · apply Subtype.ext
      dsimp only [stepBInv, stepBToVal]
      have hnotlt : ¬ (Fin.last (belowB (initSeq y.1)).card).val < (belowB (initSeq y.1)).card := by
        simp
      have hv : (if h : (Fin.last (belowB (initSeq y.1)).card).val < (belowB (initSeq y.1)).card then
          (⟨(belowB (initSeq y.1)).orderEmbOfFin rfl ⟨(Fin.last (belowB (initSeq y.1)).card).val, h⟩, by
            have hm := Finset.orderEmbOfFin_mem (belowB (initSeq y.1)) rfl ⟨(Fin.last (belowB (initSeq y.1)).card).val, h⟩
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            have hle := (initSeq y.1 (Fin.last n)).isLt; simp only [Fin.val_last] at hle; omega⟩ : Fin (n + 2))
        else ⟨(initSeq y.1 (Fin.last n)).val, by
            have hle := (initSeq y.1 (Fin.last n)).isLt; simp only [Fin.val_last] at hle; omega⟩) =
          y.1 (Fin.last (n + 1)) := by
        split_ifs
        exact Fin.ext h2.symm
      rw [hv, snocSeq_initSeq]
    · apply Subtype.ext
      dsimp only [stepBInv, stepBToVal]
      have hs : AvoidsBProp n (initSeq y.1) ∧ extB (initSeq y.1) (y.1 (Fin.last (n + 1))).val := by
        have h := y.2; rw [← snocSeq_initSeq y.1] at h; exact (avoidsB_snoc_iff _ _).mp h
      have hvlt : (y.1 (Fin.last (n + 1))).val < (initSeq y.1 (Fin.last n)).val := by
        by_contra hge; push Not at hge
        exact not_extB_between (initSeq y.1) (by omega) (by omega) hs.2
      have hvmem : (y.1 (Fin.last (n + 1))).val ∈ belowB (initSeq y.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt, hs.2⟩
      let i := ((belowB (initSeq y.1)).orderIsoOfFin rfl).symm ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩
      have hi : i.castSucc.val < (belowB (initSeq y.1)).card := i.isLt
      have hval : (belowB (initSeq y.1)).orderEmbOfFin rfl i = (y.1 (Fin.last (n + 1))).val :=
        congrArg Subtype.val (((belowB (initSeq y.1)).orderIsoOfFin rfl).apply_symm_apply
          ⟨(y.1 (Fin.last (n + 1))).val, hvmem⟩)
      have hv : (if h : i.castSucc.val < (belowB (initSeq y.1)).card then
          (⟨(belowB (initSeq y.1)).orderEmbOfFin rfl ⟨i.castSucc.val, h⟩, by
            have hm := Finset.orderEmbOfFin_mem (belowB (initSeq y.1)) rfl ⟨i.castSucc.val, h⟩
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            have hle := (initSeq y.1 (Fin.last n)).isLt; simp only [Fin.val_last] at hle; omega⟩ : Fin (n + 2))
        else ⟨(initSeq y.1 (Fin.last n)).val, by
            have hle := (initSeq y.1 (Fin.last n)).isLt; simp only [Fin.val_last] at hle; omega⟩) =
          y.1 (Fin.last (n + 1)) := by
        split_ifs
        exact Fin.ext hval
      rw [hv, snocSeq_initSeq]
  right_inv p := by
    rcases p with ⟨x, c⟩
    have hinit : initSeq (snocSeq x.1 (stepBToVal x c)) = x.1 := initSeq_snocSeq _ _
    have hlast : (snocSeq x.1 (stepBToVal x c)) (Fin.last (n + 1)) = stepBToVal x c := snocSeq_last _ _
    dsimp only [stepBInv]
    unfold stepBTo; dsimp only
    cases c with
    | inl j =>
      have hj : j.val < n + 1 - seqMax x.1 := j.isLt
      split_ifs with h1 h2
      · exact Sigma.ext (Subtype.ext hinit)
          (sum_inl_heq (congrArg (fun s => n + 1 - seqMax s) hinit)
            (congrArg (fun s => (belowB s).card + 1) hinit) _ _
            (by dsimp only; rw [hinit, hlast]; dsimp [stepBToVal]; omega))
      · exfalso; apply h1; rw [hinit, hlast]; dsimp [stepBToVal]; omega
      · exfalso; apply h1; rw [hinit, hlast]; dsimp [stepBToVal]; omega
    | inr i =>
      have hlemax : (x.1 (Fin.last n)).val ≤ seqMax x.1 := le_seqMax x.1 (Fin.last n)
      by_cases hi : i.val < (belowB x.1).card
      · have hvalEq : (stepBToVal x (Sum.inr i)).val = (belowB x.1).orderEmbOfFin rfl ⟨i.val, hi⟩ := by
          dsimp only [stepBToVal]; split_ifs; rfl
        have hvlt : (stepBToVal x (Sum.inr i)).val < (x.1 (Fin.last n)).val := by
          rw [hvalEq]
          exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (belowB x.1) rfl ⟨i.val, hi⟩)).1
        split_ifs with h1 h2
        · exfalso; rw [hinit, hlast] at h1; omega
        · exfalso; rw [hinit, hlast] at h2; omega
        · refine Sigma.ext (Subtype.ext hinit) ?_
          apply sum_inr_heq (congrArg (fun s => n + 1 - seqMax s) hinit)
            (congrArg (fun s => (belowB s).card + 1) hinit)
          have hsymm : ∀ (s' : InvSeq n) (hs' : s' = x.1) (w : ℕ)
              (hw : w = (belowB x.1).orderEmbOfFin rfl ⟨i.val, hi⟩) (hm : w ∈ belowB s'),
              (((belowB s').orderIsoOfFin rfl).symm ⟨w, hm⟩).val = i.val := by
            intro s' hs' w hw hm
            subst hs' hw
            have : (⟨(belowB x.1).orderEmbOfFin rfl ⟨i.val, hi⟩, hm⟩ : { a // a ∈ belowB x.1 }) =
                (belowB x.1).orderIsoOfFin rfl ⟨i.val, hi⟩ := Subtype.ext rfl
            rw [this, OrderIso.symm_apply_apply]
          exact hsymm (initSeq (snocSeq x.1 (stepBToVal x (Sum.inr i)))) hinit
            ((snocSeq x.1 (stepBToVal x (Sum.inr i))) (Fin.last (n + 1))).val
            ((congrArg Fin.val hlast).trans hvalEq) _
      · have hiEq : i.val = (belowB x.1).card := by have := i.isLt; simp [lblB] at this; omega
        have hvalEq : (stepBToVal x (Sum.inr i)).val = (x.1 (Fin.last n)).val := by
          dsimp only [stepBToVal]; split_ifs; rfl
        split_ifs with h1 h2
        · exfalso; rw [hinit, hlast] at h1; omega
        · refine Sigma.ext (Subtype.ext hinit) ?_
          apply sum_inr_heq (congrArg (fun s => n + 1 - seqMax s) hinit)
            (congrArg (fun s => (belowB s).card + 1) hinit)
          simp [hinit, hiEq]
        · exfalso; apply h2; rw [hinit, hlast, hvalEq]

private noncomputable def equivAvoidsBT1 (n : ℕ) : AvoidsB n ≃ (T1Layer n).1 :=
  (equivOfGenTree T1Child t1Next AvoidsB lblB
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨fun _ => ⟨0, by omega⟩, fun i j k hij hjk => by omega⟩
      left_inv := fun ⟨s, _⟩ => by
        apply Subtype.ext; funext i
        fin_cases i
        exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (s 0).isLt)).symm
      right_inv := fun _ => rfl }
    (fun ⟨s, _⟩ => by
      have hmax : seqMax s = 0 := Nat.eq_zero_of_le_zero (seqMax_le s)
      simp [lblB, hmax, belowB])
    stepB
    (fun n x c => by
      cases c with
      | inl j =>
        change lblB (n + 1) (stepBInv ⟨x, Sum.inl j⟩) = t1Next (lblB n x).1 (lblB n x).2 (Sum.inl j)
        have hj : j.val < n + 1 - seqMax x.1 := j.isLt
        let v : Fin (n + 2) := ⟨seqMax x.1 + 1 + j.val, by omega⟩
        have hgt : seqMax x.1 < v.val := by dsimp [v]; omega
        have hmax : seqMax (snocSeq x.1 v) = v.val := by rw [seqMax_snoc]; omega
        have hbel := belowB_snoc_gt_max x.1 v hgt
        simp only [lblB, stepBInv, stepBToVal, t1Next]
        rw [hmax, hbel, Nat.card_Ioo]
        exact Prod.ext (by dsimp [v]; omega) (by dsimp [v]; omega)
      | inr i =>
        change lblB (n + 1) (stepBInv ⟨x, Sum.inr i⟩) = t1Next (lblB n x).1 (lblB n x).2 (Sum.inr i)
        have hle := seqMax_le x.1
        have hlemax : (x.1 (Fin.last n)).val ≤ seqMax x.1 := le_seqMax x.1 (Fin.last n)
        simp only [lblB, stepBInv, stepBToVal, t1Next]
        split_ifs with hi
        · let v : Fin (n + 2) := ⟨(belowB x.1).orderEmbOfFin rfl ⟨i.val, hi⟩, by
            have hm := Finset.orderEmbOfFin_mem (belowB x.1) rfl ⟨i.val, hi⟩
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            have hlt2 := (x.1 (Fin.last n)).isLt; omega⟩
          have hm := Finset.orderEmbOfFin_mem (belowB x.1) rfl ⟨i.val, hi⟩
          have hvlt : v.val < (x.1 (Fin.last n)).val := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hmax : seqMax (snocSeq x.1 v) = seqMax x.1 := by rw [seqMax_snoc]; omega
          have hbel := belowB_snoc_lt_last x.1 v hm
          rw [hmax, hbel]
          exact Prod.ext (by omega) (finset_filter_lt_orderEmbOfFin_card (belowB x.1) ⟨i.val, hi⟩)
        · have hiEq : i.val = (belowB x.1).card := by have := i.isLt; simp [lblB] at this; omega
          let v : Fin (n + 2) := ⟨(x.1 (Fin.last n)).val, by have := (x.1 (Fin.last n)).isLt; omega⟩
          have hmax : seqMax (snocSeq x.1 v) = seqMax x.1 := by rw [seqMax_snoc]; dsimp [v]; omega
          have hbel := belowB_snoc_last x.1 v rfl
          rw [hmax, hbel]
          exact Prod.ext (by omega) hiEq.symm)
    n).1

-- ============================================================================
-- Part 7: Final Theorem
-- ============================================================================

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have eA : { sequence : (i : Fin (n + 1)) → Fin (i.val + 1) //
      ∀ pattern ∈ [![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![2, 0, 1]],
        ¬ ∃ positions : Fin 3 → Fin (n + 1),
          StrictMono positions ∧
            ∀ a b : Fin 3,
              (((sequence (positions a)).val < (sequence (positions b)).val) ↔
                pattern a < pattern b) ∧
              (((sequence (positions a)).val = (sequence (positions b)).val) ↔
                pattern a = pattern b) } ≃ AvoidsA n :=
    Equiv.subtypeEquivRight (fun s => avoidsA_iff_target n s)
  have eB : { sequence : (i : Fin (n + 1)) → Fin (i.val + 1) //
      ∀ pattern ∈ [![0, 1, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]],
        ¬ ∃ positions : Fin 3 → Fin (n + 1),
          StrictMono positions ∧
            ∀ a b : Fin 3,
              (((sequence (positions a)).val < (sequence (positions b)).val) ↔
                pattern a < pattern b) ∧
              (((sequence (positions a)).val = (sequence (positions b)).val) ↔
                pattern a = pattern b) } ≃ AvoidsB n :=
    Equiv.subtypeEquivRight (fun s => avoidsB_iff_target n s)
  exact Nat.card_congr ((eA.trans (equivAvoidsAT2 n)).trans ((equivT2T1 n).trans ((equivAvoidsBT1 n).symm.trans eB.symm)))
