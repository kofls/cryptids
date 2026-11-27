/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Compat
public import BusyBeaver.Calculi.ProofKit
public import BusyBeaver.Calculi.Longitudinal
import Mathlib.Tactic.Ring

/-!
# Base-4 Lazy-Carry Translated Counter Calculus (`BusyBeaver.Calculi.TranslatedCounter`)

Shared base-4 lazy-carry counter infrastructure (`dg`, `RecT`, `RP`, `rpf1`, `incf1`, `incs1`,
`LevD`, `TranslatedCounterSpec`, `nonhalt_of_base`) used to verify 6-state machines in the
`PR_TranslatedCounter.v` family.
-/

open Mathlib Relation Nat Turing BusyBeaver BusyBeaver.SixState BusyBeaver.Longitudinal
open BusyBeaver.ProofKit

namespace BusyBeaver.Calculi.TranslatedCounter

@[expose] public section

set_option quotPrecheck false in
scoped notation:65 l:66 " ⟪" q "⟫> " r:66 =>
  (⟨some q, ⟨ListBlank.head r, l, ListBlank.tail r⟩⟩ : Cfg _ _)
set_option quotPrecheck false in
scoped notation:65 l:66 " <⟪" q "⟫ " r:66 =>
  (⟨some q, ⟨ListBlank.head l, ListBlank.tail l, r⟩⟩ : Cfg _ _)
scoped notation:68 l:68 " <~ " xs:69 => ListBlank.append xs l
scoped notation "zB" => ListBlank (Fin 2)
scoped notation "zF" => List (Fin 2)

abbrev side := ListBlank (Fin 2)
abbrev z0inf : side := default

/-- Bounded 40-step execution macro built on `ProofKit.execute5`. -/
macro "execute40" : tactic =>
  `(tactic| execute5 <;> execute5 <;> execute5 <;> execute5 <;>
    execute5 <;> execute5 <;> execute5 <;> execute5)

/-- Bounded 160-step execution macro built on `execute40`. -/
macro "execute160" : tactic =>
  `(tactic| execute40 <;> execute40 <;> execute40 <;> execute40)

/-- Bounded 480-step execution macro built on `execute160`. -/
macro "execute480" : tactic =>
  `(tactic| execute160 <;> execute160 <;> execute160)

theorem Str_app_assoc (xs ys : zF) (s : side) :
    (xs ++ ys) +> s = xs +> (ys +> s) :=
  listblank_append_right_assoc xs ys s

theorem side_app (l : side) (xs ys : zF) :
    (l <~ xs) <~ ys = l <~ (ys ++ xs) :=
  listblank_append_append l xs ys

theorem lpow_shift1 (x : Fin 2) (k : ℕ) (r : side) :
    (([x] : zF) ^ k) +> ([x] +> r) = [x] +> ((([x] : zF) ^ k) +> r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ_list, List.singleton_append, listblank_append_cons, ih]
    rfl

theorem lpow_length {α : Type*} (l : List α) (n : ℕ) :
    (l ^ n).length = n * l.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul]; omega

theorem z02 {tm : Machine (Fin 2) (Fin 6)} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [tm]⊢⁺ c₂) (h2 : c₂ [tm]⊢* c₃) : c₁ [tm]⊢⁺ c₃ :=
  ReachesPlus.trans_star h1 h2

attribute [local simp]
  pow_zero_list pow_succ_list listblank_append_nil listblank_append_cons
    listblank_append_right_assoc
inductive dg where
  | Dm | D0 | D1 | D2 | D3
  deriving DecidableEq, Repr

open dg

def sc : dg → dg
  | Dm => D0 | D0 => D1 | D1 => D2 | D2 => D3 | D3 => D3

def bt : dg → List (Fin 2)
  | Dm => [1, 1, 1, 1, 1, 0]
  | D0 => [1, 1, 1, 1, 1]
  | D1 => [1, 1, 0, 1, 1, 1, 0]
  | D2 => [1, 1, 0, 1, 1, 1]
  | D3 => [1, 1, 0, 0, 1, 1, 1, 0]

def dec : dg → List (Fin 2)
  | Dm => [1, 1, 0, 1, 1, 0, 1]
  | D0 => [1, 0, 1, 1, 0, 1]
  | D1 => [1, 1, 0, 1, 1, 1, 0, 1]
  | D2 => [1, 0, 1, 1, 1, 0, 1]
  | D3 => [1, 1, 0, 1, 1, 1, 1, 0, 1]

def Bs : List dg → List (Fin 2)
  | [] => []
  | d :: ds => [1] ++ bt d ++ Bs ds

/-- Note: In `busycoq`, `l <* w` appends `w` to the head of the left stream `l` (`w +> l`). -/
def decstack : List dg → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], l => l
  | d :: ds, l => decstack ds (dec d +> l)

def Rl : dg → List (Fin 2)
  | Dm => [1, 1, 1, 0, 1, 1, 0]
  | D0 => [1, 1, 0, 1, 1, 0]
  | D1 => [1, 1, 1, 0, 1, 1, 1, 0]
  | D2 => [1, 1, 0, 1, 1, 1, 0]
  | D3 => [1, 1, 1, 0, 1, 1, 1, 1, 0]

def Er : dg → List (Fin 2)
  | Dm => [0, 0, 0, 1, 1, 1, 0, 1, 1, 1]
  | D0 => [0, 0, 0, 1, 1, 1, 1, 1, 1]
  | D1 => [0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1]
  | D2 => [0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
  | D3 => [0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1]

def Er' : dg → List (Fin 2)
  | Dm => [1, 1, 1, 0, 1, 1, 1]
  | D0 => [1, 1, 1, 1, 1, 1]
  | D1 => [0, 1, 1, 1, 0, 1, 1, 1]
  | D2 => [0, 1, 1, 1, 1, 1, 1]
  | D3 => [0, 0, 1, 1, 1, 0, 1, 1, 1]

theorem Er_split (d : dg) (r : ListBlank (Fin 2)) :
    [0] +> (Er d +> r) = [0, 0, 0, 0] +> (Er' d +> r) := by
  cases d <;> rfl

def lstack : List dg → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], l => l
  | d :: ds, l => Rl d +> lstack ds l

def Ers : List dg → List (Fin 2)
  | [] => [0, 0, 0]
  | d :: ds => Ers ds ++ Er' d

def Ercat : List dg → List (Fin 2)
  | [] => []
  | d :: ds => Ercat ds ++ Er' d

theorem Ers_cat (ds : List dg) : Ers ds = [0, 0, 0] ++ Ercat ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [Ers, Ercat, ih, List.append_assoc]

theorem Ercat_app (ds ds' : List dg) : Ercat (ds ++ ds') = Ercat ds' ++ Ercat ds := by
  induction ds with
  | nil => simp [Ercat]
  | cons d ds ih =>
    simp only [List.cons_append, Ercat, ih, List.append_assoc]

theorem bt_Er' (t : dg) (r : ListBlank (Fin 2)) :
    [1, 1] +> (Er' t +> r) = bt t +> ([1] +> ([1, 1] +> r)) := by
  cases t <;> rfl

theorem decstack_app (ds : List dg) (d : dg) (l : ListBlank (Fin 2)) :
    decstack (ds ++ [d]) l = dec d +> decstack ds l := by
  induction ds generalizing l with
  | nil => rfl
  | cons d' ds ih => exact ih (dec d' +> l)

theorem lstack_app (xs ys : List dg) (l : ListBlank (Fin 2)) :
    lstack (xs ++ ys) l = lstack xs (lstack ys l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, lstack, ih]

theorem dec_Rl (d : dg) (y : ListBlank (Fin 2)) :
    [1] +> (dec d +> y) = Rl d +> ([1] +> y) := by
  cases d <;> rfl

theorem dec_l (ds : List dg) (y : ListBlank (Fin 2)) :
    [1] +> decstack ds y = lstack ds.reverse ([1] +> y) := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    simp only [decstack, List.reverse_cons, ih, dec_Rl, lstack_app, lstack]

def EX3 : dg → List (Fin 2)
  | D0 => [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1]
  | D2 => [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1]
  | _ => []

def Bt : List dg → List (Fin 2)
  | [] => []
  | d :: ds => bt d ++ [1] ++ Bt ds

inductive top where
  | TDig (d : dg)
  | TLone
  deriving DecidableEq, Repr

open top

def topok (tp : top) : Prop := tp = TDig D1 ∨ tp = TDig D2 ∨ tp = TLone
def tbok (tp : top) : Prop := tp = TDig D1 ∨ tp = TDig D2 ∨ tp = TDig D3 ∨ tp = TLone

theorem topok_tb (tp : top) (h : topok tp) : tbok tp := by
  rcases h with rfl | rfl | rfl <;>
    [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]

def TB : top → List (Fin 2)
  | TDig D1 => [1, 1, 0, 1, 1, 1, 0, 0]
  | TDig D2 => [1, 0, 1, 1, 1, 0, 0]
  | TDig D3 => [1, 1, 0, 1, 1, 1, 1, 0, 0]
  | TDig _ => []
  | TLone => [1, 1, 0, 0]

def base (tp : top) (l : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  match tp with
  | TDig d => Rl d +> ([0] +> l)
  | TLone => [1, 1, 1, 0] +> ([0] +> l)

theorem TB_base (tp : top) (W : ListBlank (Fin 2)) (h : tbok tp) :
    [1] +> (TB tp +> W) = base tp W := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

def EXT : List (Fin 2) := [1, 1, 0, 1, 1, 0, 1, 1, 1]

-- ============================================================================
-- 3. Right-Pass Relation `RP` & Canonical Configuration `RecT` (lines 120–249)
-- ============================================================================

inductive RP : top → List dg → List dg → List (Fin 2) → top → List dg → Prop where
  | RP_nil (tp : top) (rout : List dg) : RP tp rout [] [] tp rout
  | RP_can (tp : top) (rout : List dg) (d : dg) (ds : List dg) (tx : List (Fin 2)) (tp' : top)
    (rout' : List dg) :
      d ≠ D3 → RP tp (d :: rout) ds tx tp' rout' → RP tp rout (d :: ds) tx tp' rout'
  | RP_fire (tp : top) (rout : List dg) (dh : dg) (ds : List dg) (tx : List (Fin 2)) (tp' : top)
    (rout' : List dg) :
      (dh = D0 ∨ dh = D2) → RP tp (Dm :: sc dh :: rout) ds tx tp' rout' →
      RP tp (dh :: rout) (D3 :: ds) tx tp' rout'
  | RP_top (ds : List dg) (tx : List (Fin 2)) (tp' : top) (rout' : List dg) :
      RP (TDig D3) [Dm] ds tx tp' rout' → RP (TDig D2) [] (D3 :: ds) tx tp' rout'
  | RP_detach (ds : List dg) (tx : List (Fin 2)) (tp' : top) (rout' : List dg) :
      RP TLone [] ds tx tp' rout' → RP TLone [] (D3 :: ds) (tx ++ EXT) tp' rout'
  | RP_trig (tp : top) (rout : List dg) (dh e : dg) (ds : List dg)
      (tx1 : List (Fin 2)) (tp1 : top) (rout2 : List dg) (tx2 : List (Fin 2)) (tp' : top)
        (rout' : List dg) :
      topok tp → ((dh = Dm ∧ e = D0) ∨ (dh = D1 ∧ e = D2)) →
      RP tp [] (e :: rout).reverse tx1 tp1 rout2 →
      RP tp1 rout2 (Dm :: ds) tx2 tp' rout' →
      RP tp (dh :: rout) (D3 :: ds) (tx2 ++ tx1 ++ [1, 1, 1]) tp' rout'

/-- Canonical counter configuration `lstack (d0 :: ws.reverse) (base tp l0) <* [1, 0] ⟪C⟫> r`. -/
def RecT (l0 : ListBlank (Fin 2)) (tp : top) (ws : List dg) (d0 : dg) (r : ListBlank (Fin 2)) :
    Cfg (Fin 2) (Fin 6) :=
  ([1, 0] +> lstack (d0 :: ws.reverse) (base tp l0)) ⟪C⟫> r

def OVT : List (Fin 2) := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]

def Zl : dg → List (Fin 2)
  | D1 => [0, 1, 1, 1, 1, 1, 1, 1]
  | D3 => [0, 0, 1, 1, 1, 1, 1, 1, 1]
  | _ => []

def topokb : top → Bool
  | TDig D1 | TDig D2 | TLone => true
  | _ => false

def tbokb : top → Bool
  | TDig D1 | TDig D2 | TDig D3 | TLone => true
  | _ => false

theorem topokb_ok (tp : top) (h : topokb tp = true) : topok tp := by
  rcases tp with ⟨_ | _ | _ | _ | _⟩ | _ <;> try contradiction
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem tbokb_ok (tp : top) (h : tbokb tp = true) : tbok tp := by
  rcases tp with ⟨_ | _ | _ | _ | _⟩ | _ <;> try contradiction
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

def rpf : ℕ → top → List dg → List dg → Option (List (Fin 2) × top × List dg)
  | 0, _, _, _ => none
  | _ + 1, tp, rout, [] => some ([], tp, rout)
  | n + 1, tp, rout, D3 :: ds' =>
      match rout with
      | [] =>
          match tp with
          | TDig D2 => rpf n (TDig D3) [Dm] ds'
          | TLone =>
              match rpf n TLone [] ds' with
              | some (tx, tp', r') => some (tx ++ EXT, tp', r')
              | none => none
          | _ => none
      | dh :: rout0 =>
          match dh with
          | D0 | D2 => rpf n tp (Dm :: sc dh :: rout0) ds'
          | Dm | D1 =>
              if topokb tp then
                match rpf n tp [] (sc dh :: rout0).reverse with
                | some (tx1, tp1, rout2) =>
                    match rpf n tp1 rout2 (Dm :: ds') with
                    | some (tx2, tp', r') => some (tx2 ++ tx1 ++ [1, 1, 1], tp', r')
                    | none => none
                | none => none
              else none
          | D3 => none
  | n + 1, tp, rout, d :: ds' => rpf n tp (d :: rout) ds'

theorem rpf_sound (n : ℕ) (tp : top) (rout ds : List dg) (tx : List (Fin 2)) (tp' : top) (rout' :
List dg)
    (h : rpf n tp rout ds = some (tx, tp', rout')) : RP tp rout ds tx tp' rout' := by
  induction n generalizing tp rout ds tx tp' rout' with
  | zero => contradiction
  | succ n ih =>
    rcases ds with _ | ⟨d, ds'⟩
    · simp only [rpf, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact RP.RP_nil tp rout
    · rcases d with _ | _ | _ | _ | _
      · exact RP.RP_can tp rout Dm ds' tx tp' rout' (by decide)
          (ih tp (Dm :: rout) ds' tx tp' rout' h)
      · exact RP.RP_can tp rout D0 ds' tx tp' rout' (by decide)
          (ih tp (D0 :: rout) ds' tx tp' rout' h)
      · exact RP.RP_can tp rout D1 ds' tx tp' rout' (by decide)
          (ih tp (D1 :: rout) ds' tx tp' rout' h)
      · exact RP.RP_can tp rout D2 ds' tx tp' rout' (by decide)
          (ih tp (D2 :: rout) ds' tx tp' rout' h)
      · rcases rout with _ | ⟨dh, rout0⟩
        · rcases tp with ⟨_ | _ | _ | _ | _⟩ | _ <;> try contradiction
          · exact RP.RP_top ds' tx tp' rout' (ih (TDig D3) [Dm] ds' tx tp' rout' h)
          · dsimp only [rpf] at h
            rcases h_eq : rpf n TLone [] ds' with _ | ⟨tx0, tp0, r0⟩
            · simp [h_eq] at h
            · simp only [h_eq, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact RP.RP_detach ds' tx0 tp0 r0 (ih TLone [] ds' tx0 tp0 r0 h_eq)
        · rcases dh with _ | _ | _ | _ | _
          · simp only [rpf, sc, List.reverse_cons] at h
            rcases h_tp : topokb tp with _ | _
            · simp [h_tp] at h
            · simp only [h_tp, ↓reduceIte] at h
              rcases h_e1 : rpf n tp [] (rout0.reverse ++ [D0]) with _ | ⟨tx1, tp1, rout2⟩
              · simp [h_e1] at h
              · simp only [h_e1] at h
                rcases h_e2 : rpf n tp1 rout2 (Dm :: ds') with _ | ⟨tx2, tp2, r2⟩
                · simp [h_e2] at h
                · simp only [h_e2, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact RP.RP_trig tp rout0 Dm D0 ds' tx1 tp1 rout2 tx2 tp2 r2
                    (topokb_ok tp h_tp) (Or.inl ⟨rfl, rfl⟩)
                    (ih tp [] (D0 :: rout0).reverse tx1 tp1 rout2
                      (by simpa [List.reverse_cons] using h_e1))
                    (ih tp1 rout2 (Dm :: ds') tx2 tp2 r2 h_e2)
          · exact RP.RP_fire tp rout0 D0 ds' tx tp' rout' (Or.inl rfl)
              (ih tp (Dm :: sc D0 :: rout0) ds' tx tp' rout' h)
          · simp only [rpf, sc, List.reverse_cons] at h
            rcases h_tp : topokb tp with _ | _
            · simp [h_tp] at h
            · simp only [h_tp, ↓reduceIte] at h
              rcases h_e1 : rpf n tp [] (rout0.reverse ++ [D2]) with _ | ⟨tx1, tp1, rout2⟩
              · simp [h_e1] at h
              · simp only [h_e1] at h
                rcases h_e2 : rpf n tp1 rout2 (Dm :: ds') with _ | ⟨tx2, tp2, r2⟩
                · simp [h_e2] at h
                · simp only [h_e2, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact RP.RP_trig tp rout0 D1 D2 ds' tx1 tp1 rout2 tx2 tp2 r2
                    (topokb_ok tp h_tp) (Or.inr ⟨rfl, rfl⟩)
                    (ih tp [] (D2 :: rout0).reverse tx1 tp1 rout2
                      (by simpa [List.reverse_cons] using h_e1))
                    (ih tp1 rout2 (Dm :: ds') tx2 tp2 r2 h_e2)
          · exact RP.RP_fire tp rout0 D2 ds' tx tp' rout' (Or.inr rfl)
              (ih tp (Dm :: sc D2 :: rout0) ds' tx tp' rout' h)
          · contradiction

-- ============================================================================
-- 4. Digit-Stream Well-Formedness (`scan`, `ok`, `Inv`) & Measures (`cls`, `wv`, `lv`)
-- ============================================================================

def scan (s : Bool) : List dg → Option Bool
  | [] => some s
  | D2 :: l => scan s l
  | D3 :: l => if s then scan false l else none
  | _ :: l => scan true l

abbrev ok (s : Bool) (l : List dg) : Prop := scan s l ≠ none


theorem scan_app (s : Bool) (X Y : List dg) :
    scan s (X ++ Y) = match scan s X with | some s' => scan s' Y | none => none := by
  induction X generalizing s with
  | nil => rfl
  | cons d X ih =>
    rcases d with _ | _ | _ | _ | _ <;> simp only [List.cons_append, scan]
    · exact ih true
    · exact ih true
    · exact ih true
    · exact ih s
    · rcases s with _ | _
      · rfl
      · exact ih false

def cl : dg → ℕ
  | Dm => 7 | D0 => 6 | D1 => 8 | D2 => 7 | D3 => 9

def cls : List dg → ℕ
  | [] => 0
  | d :: l => cl d + cls l

def dv : dg → ℤ
  | Dm => -1 | D0 => 0 | D1 => 1 | D2 => 2 | D3 => 3

def wv : List dg → ℤ
  | [] => 0
  | d :: l => dv d * (4 : ℤ) ^ l.length + wv l

def lv (w : List dg) : ℤ := 3 * wv w + (4 : ℤ) ^ w.length

def count3 : List dg → ℕ
  | [] => 0
  | D3 :: l => count3 l + 1
  | _ :: l => count3 l

def lowc : dg → dg
  | D2 | D3 => D3
  | d => d

abbrev Inv (ws : List dg) (d0 : dg) : Prop := ok false (ws ++ [lowc d0])


-- ============================================================================
-- 5. Level Hierarchy (`Lvl`) & Level-17 Base Word
-- ============================================================================

def Lvl (m e : ℕ) : Prop :=
  (m = 17 ∧ e = 47) ∨ (m = 35 ∧ e = 95) ∨ (m = 71 ∧ e = 191) ∨ (m = 143 ∧ e = 383) ∨
  (∃ j, m = 288 * 4 ^ j - 1 ∧ e = 768 * 4 ^ j - 1) ∨
  (∃ j, m = 576 * 4 ^ j - 1 ∧ e = 1536 * 4 ^ j - 1)

-- ============================================================================
-- 6. Additional Base-4 Stream Helpers (`dec_input`, `Bt_Bs`, `incf`, `incs`, `MLONE`)
-- ============================================================================

theorem dec_input (t : dg) (ts : List dg) (r : zB) :
    [1, 1] +> (Ercat (t :: ts).reverse +> r) = bt t +> (Bs ts +> ([1] +> ([1, 1] +> r))) := by
  induction ts generalizing t r with
  | nil =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Ercat, Bs,
      listblank_append_nil]
    exact bt_Er' t r
  | cons t' ts ih =>
    have hrev : (t :: t' :: ts).reverse = (t' :: ts).reverse ++ [t] := List.reverse_cons
    rw [hrev, Ercat_app]
    dsimp only [Ercat, List.nil_append]
    rw [listblank_append_right_assoc, bt_Er', ih t' r]
    simp only [Bs, listblank_append_right_assoc, listblank_append_cons, listblank_append_nil]

theorem Bt_Bs (t : dg) (ts : List dg) (r : zB) :
    bt t +> (Bs ts +> ([1] +> r)) = Bt (t :: ts) +> r := by
  induction ts generalizing t r with
  | nil =>
    simp only [Bs, Bt, List.append_nil, listblank_append_right_assoc, listblank_append_nil]
  | cons t' ts ih =>
    simp only [Bs, Bt, listblank_append_right_assoc, listblank_append_cons, listblank_append_nil]
    have ih' := ih t' r
    simp only [Bt, listblank_append_right_assoc, listblank_append_cons, listblank_append_nil] at ih'
    rw [ih']

theorem dec_inputB (ds : List dg) (r : zB) (h : ds ≠ []) :
    [1, 1] +> (Ercat ds.reverse +> r) = Bt ds +> ([1, 1] +> r) := by
  rcases ds with _ | ⟨t, ts⟩
  · contradiction
  · rw [dec_input, Bt_Bs]

theorem rev_cons_nn (e : dg) (rout : List dg) : (e :: rout).reverse ≠ [] := by
  simp

def S2T : List ℕ → zB → zB
  | [], l => l
  | k :: ks, l => [0, 1, 1, 0] +> (([1] : zF) ^ (k + 2) +> S2T ks l)

def S3B : List ℕ → zF
  | [] => []
  | k :: ks => S3B ks ++ ([0] : zF) ^ k ++ [1, 1, 1, 1, 1, 1]

def incf (n : ℕ) (tp : top) (ws : List dg) (d0 : dg) : Option (zF × top × List dg × dg) :=
  match d0 with
  | D0 | D2 => some ([], tp, ws, sc d0)
  | D1 =>
      if topokb tp then
        match ws with
        | [] => some ([1, 1, 1], tp, [], D2)
        | _ =>
            match rpf n tp [] ws with
            | some (tx, tp', rout) =>
                if tbokb tp' then some (tx ++ [1, 1, 1], tp', rout.reverse, D2) else none
            | none => none
      else none
  | D3 =>
      if topokb tp then
        match ws with
        | [] => none
        | _ =>
            match rpf n tp [] ws with
            | some (tx, tp1, d1 :: rout) =>
                match d1 with
                | D0 | D2 =>
                    if tbokb tp1 then some (tx ++ [1, 1, 1], tp1, rout.reverse ++
                      [sc d1], D0) else none
                | Dm | D1 =>
                    if topokb tp1 then
                      match rpf n tp1 [] (sc d1 :: rout).reverse with
                      | some (tx2, tp', rout2) =>
                          if tbokb tp' then
                            some (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1], tp', rout2.reverse, D0)
                          else none
                      | none => none
                    else none
                | D3 => none
            | _ => none
      else none
  | Dm => none

def incs (n : ℕ) : ℕ → top → List dg → dg → Option (zF × top × List dg × dg)
  | 0, tp, ws, d0 => some ([], tp, ws, d0)
  | k + 1, tp, ws, d0 =>
      match incf n tp ws d0 with
      | some (g, tp1, ws1, d1) =>
          match incs n k tp1 ws1 d1 with
          | some (g2, tp', ws', d') => some (g2 ++ g, tp', ws', d')
          | none => none
      | none => none

def MLONE : zF :=
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0,
   1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0]

def mfacts (MT : List dg) (ML : dg) (MZ n : ℕ) (SA : Fin 6) : Prop :=
  3 * (n + 1) + cls MT + cl ML = 52 + MZ ∧
  count3 (MT ++ [ML]) = 0 ∧
  ML ≠ Dm ∧
  MT.length = 6 ∧
  (∀ s, ok s (MT ++ [lowc ML])) ∧
  SA ≠ C

def mchain (tm : Machine (Fin 2) (Fin 6)) (SA : Fin 6) (MREC : zF) (Y : zF) : List zF → Prop
  | [] => ∀ l r : zB, (l ⟪C⟫> ([1, 1] +> (Y +> r))) [tm]⊢* ((MREC +> l) ⟪C⟫> r)
  | Y' :: Ys =>
      (∀ l r : zB,
        (l ⟪C⟫> ([1, 1] +> (Y +> r))) [tm]⊢* (([1] +> l) ⟪SA⟫> ([0, 0, 0, 0] +> (Y' +> r)))) ∧
      mchain tm SA MREC Y' Ys


/-- Machine-specific local rewrite rules and restart parameters for `TranslatedCounter`. -/
class TranslatedCounterSpec where
  tm : Machine (Fin 2) (Fin 6)
  SA : Fin 6
  EXT1 : zF
  MT : List dg
  ML : dg
  MZ : ℕ
  MREC : zF
  MY0 : zF
  MYs : List zF
  mf : mfacts MT ML MZ MYs.length SA
  decode1 : ∀ (d : dg) (l r : zB), d ≠ D3 →
    (l ⟪C⟫> (bt d +> ([1] +> r))) [tm]⊢* ((dec d +> l) ⟪C⟫> r)
  erase1 : ∀ (d : dg) (l r : zB),
    ((Rl d +> l) ⟪SA⟫> ([0, 0, 0, 0] +> r)) [tm]⊢* (l ⟪SA⟫> ([0] +> (Er d +> r)))
  low1 : ∀ (l r : zB),
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪SA⟫> ([0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r))
  turn1 : ∀ (l r : zB),
    (([0] +> l) ⟪SA⟫> ([0, 0, 0, 0] +> (Er' D1 +> r))) [tm]⊢*
      (([1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1] +> l) ⟪C⟫> ([1, 1] +> r))
  turn2 : ∀ (l r : zB),
    (([0] +> l) ⟪SA⟫> ([0, 0, 0, 0] +> (Er' D2 +> r))) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 0, 1, 1, 1] +> l) ⟪C⟫> ([1, 1] +> r))
  lowexit1 : ∀ (l r : zB),
    (l ⟪C⟫> ([1, 1, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  fast : ∀ (l r : zB),
    (([1, 0, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  low3 : ∀ (l r : zB),
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪SA⟫> ([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r))
  exit3_0 : ∀ (l r : zB),
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  exit3_2 : ∀ (l r : zB),
    ((dec D2 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  trig_m : ∀ (l r : zB),
    ((dec Dm +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0] +> (Er D0 +> ([1, 1, 1, 1, 1, 1, 1] +> r))))
  trig_1 : ∀ (l r : zB),
    ((dec D1 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0] +> (Er D2 +> ([1, 1, 1, 1, 1, 1, 1] +> r))))
  exitT : ∀ (l r : zB),
    (l ⟪C⟫> ([1, 1, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  fire2 : ∀ (l r : zB),
    (([1, 0] +> l) ⟪C⟫> (bt D3 +> ([1] +> r))) [tm]⊢*
      ((dec Dm +> ([1, 1, 0, 1] +> l)) ⟪C⟫> r)
  fire3_m : ∀ (l r : zB),
    (([1, 1, 0, 1, 1, 0] +> l) ⟪C⟫> (bt D3 +> r)) [tm]⊢*
      (l ⟪SA⟫> ([0] +> (Er D0 +> ([1, 1, 1, 0] +> r))))
  fire3_1 : ∀ (l r : zB),
    (([1, 1, 0, 1, 1, 1, 0] +> l) ⟪C⟫> (bt D3 +> r)) [tm]⊢*
      (l ⟪SA⟫> ([0] +> (Er D2 +> ([1, 1, 1, 0] +> r))))
  turnL : ∀ (l r : zB),
    (([1, 1, 1, 0] +> ([0] +> l)) ⟪SA⟫> ([0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 1, 0, 0] +> ([1, 1, 1] +> l)) ⟪C⟫> ([1, 1] +> r))
  detach : ∀ (W r : zB),
    (([1, 1, 0, 0] +> W) ⟪C⟫> (bt D3 +> ([1] +> r))) [tm]⊢*
      (([1, 1, 0, 0] +> (EXT +> W)) ⟪C⟫> r)
  top3 : ∀ (l r : zB),
    (([0] +> ([1] +> l)) ⟪SA⟫> ([0, 0, 0, 0] +> (Er' D3 +> r))) [tm]⊢*
      (l <⟪SA⟫ (OVT +> r))
  era1 : ∀ (l r : zB),
    (([1] +> l) <⟪SA⟫ r) [tm]⊢* (l <⟪SA⟫ ([0] +> r))
  exhaust : ∀ (l r : zB),
    (([1, 0] +> ([1, 1, 1, 0, 1, 1, 1, 1, 0] +>
      ([1, 1, 1, 0] +> ([0] +> ([1, 1] +> ([0] +> ([1, 1, 0] +> l)))))))
      ⟪C⟫> ([0, 0, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 1, 0] +> l) ⟪SA⟫>
        ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0] +>
          (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ EXT1) +> r)))
  mark : ∀ (l r : zB),
    (([1, 1, 0, 1] +> l) ⟪SA⟫> ([0, 0, 0, 0] +> r)) [tm]⊢*
      (l ⟪SA⟫> ([1, 0, 1, 1, 1, 1, 1, 1] +> r))
  absorb : ∀ (l r : zB),
    (([1, 0] +> l) ⟪C⟫> ([1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0] +> ([1, 1, 0, 1, 1, 0] +> l)) ⟪C⟫> r)
  opening : ∀ (l r : zB),
    (([1, 0] +> l) ⟪C⟫> ([0, 1, 1, 1, 1, 1, 1, 1, 0, 1] +> r)) [tm]⊢*
      (([1, 1, 0, 0] +> ([1, 1, 0, 1, 1, 1] +> ([0, 0] +> l))) ⟪C⟫> r)
  seed : ∀ (r : zB),
    ((default : zB) <⟪SA⟫ ([0] +> r)) [tm]⊢* ((default : zB) ⟪A⟫> ([0, 0] +> r))
  rs_open : ∀ (l r : zB),
    (([1, 1, 1] +> ([0, 0] +> ([1, 1, 0] +> l))) ⟪SA⟫> ([0, 0, 0, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] +> l) ⟪C⟫> r)
  low9 : ∀ (l r : zB),
    (([1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] +> l) ⟪C⟫> ([0, 0] +> r)) [tm]⊢*
      (l ⟪SA⟫> ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r))
  trig_mg : ∀ (l r : zB),
    ((dec Dm +> l) ⟪C⟫> ([1, 1, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0] +> (Er D0 +> r)))
  e2_0 : ∀ (l r : zB),
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0] +> (Er D2 +> r)))
  trig_1g : ∀ (l r : zB),
    ((dec D1 +> l) ⟪C⟫> ([1, 1, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0] +> (Er D2 +> r)))
  e2_2 : ∀ (l r : zB),
    ((dec D2 +> l) ⟪C⟫> ([1, 1, 0, 0, 0, 0, 0] +> r)) [tm]⊢*
      (([1] +> l) ⟪SA⟫> ([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] +> r))
  e3_0 : ∀ (l r : zB),
    ((dec D0 +> l) ⟪C⟫> ([1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  e3_m2 : ∀ (l r : zB),
    (l ⟪C⟫> ([1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r)) [tm]⊢*
      (([1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1] +> l) ⟪C⟫> r)
  mg0 : ∀ (l r : zB),
    ((MLONE +> l) ⟪C⟫> (EXT1 +> (([0] : zF) ^ MZ +> r))) [tm]⊢*
      (l ⟪SA⟫> ([0, 0, 0, 0] +> (MY0 +> r)))
  mrec : ∀ Y : zB, MREC +> Y = [1, 0] +> lstack (ML :: MT.reverse) ([1] +> Y)
  mgc : mchain tm SA MREC MY0 MYs

abbrev TranslatedCounterSpec.EXR (S : TranslatedCounterSpec) : zF :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ S.EXT1

abbrev TranslatedCounterSpec.MR (S : TranslatedCounterSpec) : ℕ :=
  3 * (S.MYs.length + 1)
theorem ok_mono (l : List dg) (h : ok false l) : ok true l := by
  unfold ok at *
  induction l with
  | nil => simp [scan]
  | cons d l ih =>
    cases d <;> simp only [scan] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ih h
    · contradiction

theorem ok_app_l (s : Bool) (X Y : List dg) (h : ok s (X ++ Y)) :
    ∃ s', scan s X = some s' ∧ ok s' Y := by
  unfold ok at *
  rw [scan_app] at h
  cases hX : scan s X with
  | none => simp [hX] at h
  | some s' => exact ⟨s', rfl, by simpa [hX] using h⟩

theorem ok_app_r (s : Bool) (X : List dg) (s' : Bool) (Y : List dg)
    (hX : scan s X = some s') (hY : ok s' Y) : ok s (X ++ Y) := by
  unfold ok at *
  rw [scan_app, hX]
  exact hY

theorem ok_fire (s : Bool) (X : List dg) (dh : dg) (Z : List dg)
    (hdh : dh = D0 ∨ dh = D2) (h : ok s (X ++ [dh, D3] ++ Z)) :
    ok s (X ++ [sc dh, Dm] ++ Z) := by
  rw [List.append_assoc] at h ⊢
  obtain ⟨s0, hE, h0⟩ := ok_app_l s X _ h
  apply ok_app_r s X s0 _ hE
  rcases hdh with rfl | rfl
  · unfold ok at h0 ⊢
    dsimp [scan, sc] at h0 ⊢
    exact ok_mono Z h0
  · rcases s0 with _ | _
    · unfold ok at h0; dsimp [scan] at h0; contradiction
    · unfold ok at h0 ⊢; dsimp [scan, sc] at h0 ⊢; exact ok_mono Z h0

theorem ok_trig (s : Bool) (X : List dg) (dh : dg) (Z : List dg)
    (hdh : dh = Dm ∨ dh = D1) (h : ok s (X ++ [dh, D3] ++ Z)) :
    ok s (X ++ [sc dh, Dm] ++ Z) := by
  rw [List.append_assoc] at h ⊢
  obtain ⟨s0, hE, h0⟩ := ok_app_l s X _ h
  apply ok_app_r s X s0 _ hE
  rcases hdh with rfl | rfl <;> {
    unfold ok at h0 ⊢
    dsimp [scan, sc] at h0 ⊢
    exact ok_mono Z h0
  }

theorem ok_prefix (s : Bool) (X Y : List dg) (h : ok s (X ++ Y)) : ok s X := by
  obtain ⟨s', hE, _⟩ := ok_app_l s X Y h
  unfold ok; simp [hE]

def dtop (tp : top) : Prop := tp = TDig D2 ∨ tp = TLone

theorem rev_two (a b : dg) (l : List dg) : (b :: a :: l).reverse = l.reverse ++ [a, b] := by
  simp [List.reverse_cons, List.append_assoc]

theorem rp_mono {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (hRP : RP tp rout ds tx tp' rout') (hdt : dtop tp) :
    ∀ Y : List dg, ok false (rout.reverse ++ ds ++ Y) → tp' = tp ∧
      ok false (rout'.reverse ++ Y) := by
  induction hRP with
  | RP_nil tp rout =>
    intro Y h; exact ⟨rfl, by simpa using h⟩
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    intro Y h; apply ih hdt
    simpa [List.reverse_cons, List.append_assoc] using h
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    intro Y h; apply ih hdt
    rw [rev_two, List.append_assoc]
    have h' : ok false (rout.reverse ++ [dh, D3] ++ (ds ++ Y)) := by
      simpa [List.reverse_cons, List.append_assoc] using h
    simpa [List.append_assoc] using ok_fire false rout.reverse dh (ds ++ Y) hdh h'
  | RP_top ds tx tp' rout' _ _ =>
    intro Y h; unfold ok at h; dsimp [scan] at h; contradiction
  | RP_detach ds tx tp' rout' _ _ =>
    intro Y h; unfold ok at h; dsimp [scan] at h; contradiction
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde _ _ ih1 ih2 =>
    intro Y h
    have he : e = sc dh := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdh : dh = Dm ∨ dh = D1 := by rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have h' : ok false (rout.reverse ++ [dh, D3] ++ (ds ++ Y)) := by
      simpa [List.reverse_cons, List.append_assoc] using h
    have h1 : ok false (([] : List dg).reverse ++ (e :: rout).reverse ++ (Dm :: ds ++ Y)) := by
      rw [he]
      simpa [List.reverse_cons, List.append_assoc] using ok_trig false rout.reverse dh (ds ++
        Y) hdh h'
    obtain ⟨rfl, h2⟩ := ih1 hdt (Dm :: ds ++ Y) h1
    exact ih2 hdt Y (by simpa [List.append_assoc] using h2)

theorem cls_app (X Y : List dg) : cls (X ++ Y) = cls X + cls Y := by
  induction X with
  | nil => simp [cls]
  | cons d X ih => simp only [List.cons_append, cls, ih]; omega

theorem cls_rev (l : List dg) : cls l.reverse = cls l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.reverse_cons, cls_app, cls, ih]; omega

theorem wv_app (X Y : List dg) : wv (X ++ Y) = wv X * (4 : ℤ) ^ Y.length + wv Y := by
  induction X with
  | nil => simp [wv]
  | cons d X ih =>
    simp only [List.cons_append, wv, ih, List.length_append, pow_add]
    ring

theorem ok_33 (s : Bool) (X Z : List dg) (h : ok s (X ++ [D3, D3] ++ Z)) : False := by
  rw [List.append_assoc] at h
  obtain ⟨s0, _, h0⟩ := ok_app_l s X ([D3, D3] ++ Z) h
  rcases s0 with _ | _ <;> { unfold ok at h0; dsimp [scan] at h0; contradiction }

theorem lpow_add {α : Type*} (l : List α) (a b : ℕ) : l ^ (a + b) = l ^ a ++ l ^ b := by
  induction a with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, ih, List.append_assoc]

theorem rp_meas {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (hRP : RP tp rout ds tx tp' rout') (hdt : dtop tp) (hok : ok false (rout.reverse ++ ds)) :
    rout'.length = rout.length + ds.length ∧
    cls rout' + tx.length = cls rout + cls ds ∧
    wv rout'.reverse = wv (rout.reverse ++ ds) ∧
    ∃ k : ℕ, tx = ([1] : zF) ^ k := by
  induction hRP with
  | RP_nil tp rout =>
    exact ⟨by simp, by simp [cls], by simp, ⟨0, rfl⟩⟩
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    have hok' : ok false ((d :: rout).reverse ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    obtain ⟨e1, e2, e3, k, hk⟩ := ih hdt hok'
    refine ⟨by simp [e1]; omega, by simp [cls, e2]; omega, ?_, ⟨k, hk⟩⟩
    simpa [List.reverse_cons, List.append_assoc] using e3
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    have hok' : ok false ((Dm :: sc dh :: rout).reverse ++ ds) := by
      rw [rev_two, List.append_assoc]
      simpa [List.append_assoc] using ok_fire false rout.reverse dh ds hdh hok0
    obtain ⟨e1, e2, e3, k, hk⟩ := ih hdt hok'
    rw [rev_two] at e3
    rcases hdh with rfl | rfl <;> {
      refine ⟨by simp [e1]; omega, by simp [cls, cl, sc, e2]; omega, ?_, ⟨k, hk⟩⟩
      rw [e3, List.reverse_cons]
      simp only [List.append_assoc, wv_app, wv, dv, sc, List.length_append, List.length_cons,
        List.length_nil, pow_add, pow_succ, pow_zero]
      ring
    }
  | RP_top ds tx tp' rout' _ _ =>
    unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_detach ds tx tp' rout' _ _ =>
    unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde h1 h2 ih1 ih2 =>
    have he : e = sc dh := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdh : dh = Dm ∨ dh = D1 := by rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    have hs : ok false (rout.reverse ++ [e, Dm] ++ ds) := by
      rw [he]; exact ok_trig false rout.reverse dh ds hdh hok0
    have hs1 : ok false (([] : List dg).reverse ++ (e :: rout).reverse) := by
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons]
      apply ok_prefix false (rout.reverse ++ [e]) (Dm :: ds)
      simpa [List.append_assoc] using hs
    have hs_mono : ok false (([] : List dg).reverse ++ (e :: rout).reverse ++ (Dm :: ds)) := by
      simpa [List.reverse_cons, List.append_assoc] using hs
    obtain ⟨rfl, hs2⟩ := rp_mono h1 hdt (Dm :: ds) hs_mono
    obtain ⟨f1, f2, f3, k1, hk1⟩ := ih1 hdt hs1
    obtain ⟨g1, g2, g3, k2, hk2⟩ := ih2 hdt hs2
    simp only [List.length_nil, List.length_reverse, List.length_cons, Nat.zero_add] at f1
    have f2' : cls rout2 + tx1.length = cl e + cls rout := by
      have := f2; simp only [cls, cls_rev] at this; omega
    simp only [List.reverse_nil, List.reverse_cons, List.nil_append] at f3
    refine ⟨by simp [g1, f1], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, cls, cl] at g2 ⊢
      subst he; rcases hdh with rfl | rfl <;> { dsimp [sc, cl] at f2' ⊢; omega }
    · rw [g3]
      rw [show rout2.reverse ++ Dm :: ds = (rout2.reverse ++ [Dm]) ++ ds by simp]
      rw [wv_app, wv_app, f3, wv_app, List.reverse_cons]
      subst he; rcases hdh with rfl | rfl <;> {
        simp only [List.append_assoc, wv_app, wv, dv, sc, List.length_append, List.length_cons,
          List.length_nil, pow_add, pow_succ, pow_zero]
        ring
      }
    · refine ⟨k2 + (k1 + 3), ?_⟩
      rw [hk1, hk2, lpow_add, lpow_add, ← List.append_assoc]
      rfl

theorem count3_can (x : dg) (l : List dg) (hx : x ≠ D3) : count3 (x :: l) = count3 l := by
  cases x <;> first | rfl | contradiction

theorem dg3_dec (x : dg) : x ≠ D3 ∨ x = D3 := by
  cases x <;> simp

theorem rp_exists {tp : top} (hdt : dtop tp) :
    ∀ T n3 d : ℕ, ∀ rout ds : List dg,
      rout.length + ds.length ≤ T →
      count3 ds ≤ n3 →
      ds.length ≤ d →
      ok false (rout.reverse ++ ds) →
      ∃ tx rout', RP tp rout ds tx tp rout' := by
  have htp : topok tp := by rcases hdt with rfl | rfl <;> unfold topok <;> simp
  intro T
  induction T with
  | zero =>
    intro n3 d rout ds hT _ _ _
    cases ds with
    | nil => exact ⟨[], rout, RP.RP_nil tp rout⟩
    | cons x ds => simp at hT
  | succ T ihT =>
    intro n3
    induction n3 with
    | zero =>
      intro d
      induction d with
      | zero =>
        intro rout ds _ _ hd _
        cases ds with
        | nil => exact ⟨[], rout, RP.RP_nil tp rout⟩
        | cons x ds => simp at hd
      | succ d ihd =>
        intro rout ds hT hn hd hok
        cases ds with
        | nil => exact ⟨[], rout, RP.RP_nil tp rout⟩
        | cons x ds =>
          rcases dg3_dec x with hx | rfl
          · rw [count3_can x ds hx] at hn
            have hok' : ok false ((x :: rout).reverse ++ ds) := by
              simpa [List.reverse_cons, List.append_assoc] using hok
            obtain ⟨tx, rout', hr⟩ :=
              ihd (x :: rout) ds (by simp at hT ⊢; omega) hn (by simp at hd; omega) hok'
            exact ⟨tx, rout', RP.RP_can tp rout x ds tx tp rout' hx hr⟩
          · simp [count3] at hn
    | succ n3 ihn =>
      intro d
      induction d with
      | zero =>
        intro rout ds _ _ hd _
        cases ds with
        | nil => exact ⟨[], rout, RP.RP_nil tp rout⟩
        | cons x ds => simp at hd
      | succ d ihd =>
        intro rout ds hT hn hd hok
        cases ds with
        | nil => exact ⟨[], rout, RP.RP_nil tp rout⟩
        | cons x ds =>
          rcases dg3_dec x with hx | rfl
          · rw [count3_can x ds hx] at hn
            have hok' : ok false ((x :: rout).reverse ++ ds) := by
              simpa [List.reverse_cons, List.append_assoc] using hok
            obtain ⟨tx, rout', hr⟩ :=
              ihd (x :: rout) ds (by simp at hT ⊢; omega) hn (by simp at hd; omega) hok'
            exact ⟨tx, rout', RP.RP_can tp rout x ds tx tp rout' hx hr⟩
          · simp only [count3, List.length_cons] at hn hd hT
            cases rout with
            | nil =>
              unfold ok at hok; dsimp [scan] at hok; contradiction
            | cons dh rout0 =>
              simp only [List.length_cons] at hT
              have hok0 : ok false (rout0.reverse ++ [dh, D3] ++ ds) := by
                simpa [List.reverse_cons, List.append_assoc] using hok
              have hdh : (dh = Dm ∨ dh = D1) ∨ (dh = D0 ∨ dh = D2) ∨ dh = D3 := by
                cases dh <;> simp
              rcases hdh with hde | hf | rfl
              · have hs : ok false (rout0.reverse ++ [sc dh, Dm] ++ ds) :=
                  ok_trig false rout0.reverse dh ds hde hok0
                have hs1 : ok false (([] : List dg).reverse ++ (sc dh :: rout0).reverse) := by
                  simp only [List.reverse_nil, List.nil_append, List.reverse_cons]
                  apply ok_prefix false (rout0.reverse ++ [sc dh]) (Dm :: ds)
                  simpa [List.append_assoc] using hs
                obtain ⟨tx1, rout2, hr1⟩ :=
                  ihT (count3 (sc dh :: rout0).reverse) (sc dh :: rout0).reverse.length []
                    (sc dh :: rout0).reverse
                    (by simp; omega) (le_refl _) (le_refl _) hs1
                have hs_mono : ok false (([] : List dg).reverse ++ (sc dh :: rout0).reverse ++
                  (Dm :: ds)) := by
                  simpa [List.reverse_cons, List.append_assoc] using hs
                obtain ⟨_, hs2⟩ := rp_mono hr1 hdt (Dm :: ds) hs_mono
                obtain ⟨L1, _⟩ := rp_meas hr1 hdt hs1
                obtain ⟨tx2, rout', hr2⟩ :=
                  ihn (ds.length + 1) rout2 (Dm :: ds)
                    (by simp at L1 ⊢; omega) (by simp [count3]; omega) (by simp) hs2
                refine ⟨tx2 ++ tx1 ++ [1, 1, 1], rout',
                  RP.RP_trig tp rout0 dh (sc dh) ds tx1 tp rout2 tx2 tp rout' htp ?_ hr1 hr2⟩
                rcases hde with rfl | rfl <;> simp [sc]
              · have hok_f : ok false ((Dm :: sc dh :: rout0).reverse ++ ds) := by
                  rw [rev_two, List.append_assoc]
                  simpa [List.append_assoc] using ok_fire false rout0.reverse dh ds hf hok0
                obtain ⟨tx, rout', hr⟩ :=
                  ihn d (Dm :: sc dh :: rout0) ds
                    (by simp; omega) (by omega) (by omega) hok_f
                exact ⟨tx, rout', RP.RP_fire tp rout0 dh ds tx tp rout' hf hr⟩
              · exact False.elim (ok_33 false rout0.reverse ds hok0)

theorem count3_app (X Y : List dg) : count3 (X ++ Y) = count3 X + count3 Y := by
  induction X with
  | nil => simp [count3]
  | cons d X ih =>
    cases d <;> simp only [List.cons_append, count3, ih]
    omega

theorem rp_3free {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (hRP : RP tp rout ds tx tp' rout') (h3 : count3 ds = 0) :
    tx = [] ∧ tp' = tp ∧ rout' = ds.reverse ++ rout := by
  induction hRP with
  | RP_nil tp rout => exact ⟨rfl, rfl, by simp⟩
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    rw [count3_can d ds hd] at h3
    obtain ⟨rfl, rfl, rfl⟩ := ih h3
    exact ⟨rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
  | RP_fire _ _ _ ds _ _ _ _ _ _ => simp [count3] at h3
  | RP_top ds _ _ _ _ _ => simp [count3] at h3
  | RP_detach ds _ _ _ _ _ => simp [count3] at h3
  | RP_trig _ _ _ _ ds _ _ _ _ _ _ _ _ _ _ _ _ => simp [count3] at h3

theorem scan_true_3free (B : List dg) (h : count3 B = 0) : scan true B = some true := by
  induction B with
  | nil => rfl
  | cons d B ih =>
    cases d <;> simp only [count3, scan] at h ⊢ <;> first | exact ih h | omega

theorem rp_lowest {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (hRP : RP tp rout ds tx tp' rout') (hdt : dtop tp)
    (hok : ok false (rout.reverse ++ ds)) (h3 : count3 ds ≠ 0) :
    ∃ X B, rout'.reverse = X ++ Dm :: B ∧ count3 B = 0 := by
  induction hRP with
  | RP_nil tp rout => simp [count3] at h3
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    rw [count3_can d ds hd] at h3
    exact ih hdt (by simpa [List.reverse_cons, List.append_assoc] using hok) h3
  | RP_fire tp rout dh ds tx tp' rout' hdh h1 ih =>
    by_cases hE : count3 ds = 0
    · obtain ⟨_, _, rfl⟩ := rp_3free h1 hE
      refine ⟨rout.reverse ++ [sc dh], ds, ?_, hE⟩
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    · apply ih hdt _ hE
      rw [rev_two, List.append_assoc]
      have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
        simpa [List.reverse_cons, List.append_assoc] using hok
      simpa [List.append_assoc] using ok_fire false rout.reverse dh ds hdh hok0
  | RP_top ds _ _ _ _ _ => unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_detach ds _ _ _ _ _ => unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde h1 h2 ih1 ih2 =>
    have he : e = sc dh := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdh : dh = Dm ∨ dh = D1 := by rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    have hs : ok false (rout.reverse ++ [e, Dm] ++ ds) := by
      rw [he]; exact ok_trig false rout.reverse dh ds hdh hok0
    have hs_mono : ok false (([] : List dg).reverse ++ (e :: rout).reverse ++ (Dm :: ds)) := by
      simpa [List.reverse_cons, List.append_assoc] using hs
    obtain ⟨rfl, hs2⟩ := rp_mono h1 hdt (Dm :: ds) hs_mono
    by_cases hE : count3 ds = 0
    · obtain ⟨_, _, rfl⟩ := rp_3free h2 hE
      refine ⟨rout2.reverse, ds, ?_, hE⟩
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    · exact ih2 hdt hs2 (by simpa [count3] using hE)

theorem Inv_word (ws : List dg) (d0 : dg) (h : Inv ws d0) : ok false (ws ++ [d0]) := by
  unfold Inv at h
  obtain ⟨s, hE, h0⟩ := ok_app_l false ws [lowc d0] h
  apply ok_app_r false ws s [d0] hE
  unfold ok at h0 ⊢
  cases d0 <;> cases s <;> dsimp [lowc, scan] at h0 ⊢ <;> first | decide | contradiction

theorem ok_stop (s : Bool) (X : List dg) (d : dg)
    (hd : d = Dm ∨ d = D0 ∨ d = D1) (h : ok s X) : ok s (X ++ [d]) := by
  unfold ok at h ⊢
  rw [scan_app]
  cases hX : scan s X with
  | none => contradiction
  | some s' => rcases hd with rfl | rfl | rfl <;> simp [scan]

theorem ok_after_pass {tp : top} {ws : List dg} {tx : zF} {rout : List dg}
    (hr : RP tp [] ws tx tp rout) (hdt : dtop tp) (hok : ok false ws)
    (hEx : ∃ d, d ∈ ws ∧ d ≠ D2) : ok false (rout.reverse ++ [D3]) := by
  obtain ⟨_, hm⟩ := rp_mono hr hdt [] (by simpa using hok)
  simp only [List.append_nil] at hm
  by_cases hE : count3 ws = 0
  · obtain ⟨_, _, rfl⟩ := rp_3free hr hE
    simp only [List.append_nil, List.reverse_reverse]
    obtain ⟨d, hin, hd⟩ := hEx
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hin
    have hEB : count3 B = 0 := by
      rw [count3_app] at hE; cases d <;> simp [count3] at hE <;> omega
    have hEd : d = Dm ∨ d = D0 ∨ d = D1 := by
      rw [count3_app] at hE; cases d <;> simp [count3] at hE hd ⊢
    obtain ⟨s, hEs, _⟩ := ok_app_l false A (d :: B) hok
    unfold ok
    rw [List.append_assoc, scan_app, hEs]
    rcases hEd with rfl | rfl | rfl <;> {
      dsimp [scan]
      rw [scan_app, scan_true_3free B hEB]
      simp [scan]
    }
  · obtain ⟨X, B, hEX, hEB⟩ := rp_lowest hr hdt (by simpa using hok) hE
    rw [hEX] at hm ⊢
    obtain ⟨s, hEs, _⟩ := ok_app_l false X (Dm :: B) hm
    unfold ok
    rw [List.append_assoc, scan_app, hEs]
    dsimp [scan]
    rw [scan_app, scan_true_3free B hEB]
    simp [scan]

theorem pow4_ge1 (n : ℕ) : (1 : ℤ) ≤ (4 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem wv_upper (w : List dg) :
    ∀ s : Bool, ok s w →
      12 * wv w ≤ 8 * ((4 : ℤ) ^ w.length - 1) + (if s then 3 * (4 : ℤ) ^ w.length else 0) := by
  induction w with
  | nil => intro s _; cases s <;> simp [wv]
  | cons d w ih =>
    intro s h
    have hp := pow4_ge1 w.length
    unfold ok at h
    simp only [wv, List.length_cons, pow_succ]
    cases d <;> dsimp [scan, dv] at h ⊢
    · have := ih true h; cases s <;> dsimp at * <;> omega
    · have := ih true h; cases s <;> dsimp at * <;> omega
    · have := ih true h; cases s <;> dsimp at * <;> omega
    · have := ih s h; cases s <;> dsimp at * <;> omega
    · cases s with
      | false => contradiction
      | true => have := ih false h; dsimp at *; omega

theorem wv_lower (w : List dg) : -((4 : ℤ) ^ w.length - 1) ≤ 3 * wv w := by
  induction w with
  | nil => simp [wv]
  | cons d w ih =>
    have hp := pow4_ge1 w.length
    simp only [wv, List.length_cons, pow_succ]
    cases d <;> dsimp [dv] <;> omega

def pos012 (d : dg) : Prop := d = D0 ∨ d = D1 ∨ d = D2

theorem wv_pos012 (c : List dg) (h : ∀ d ∈ c, pos012 d) :
    0 ≤ wv c ∧ 3 * wv c ≤ 2 * ((4 : ℤ) ^ c.length - 1) := by
  induction c with
  | nil => simp [wv]
  | cons d c ih =>
    have hd : pos012 d := h d List.mem_cons_self
    have hc : ∀ x ∈ c, pos012 x := fun x hx => h x (List.mem_cons_of_mem d hx)
    obtain ⟨L, U⟩ := ih hc
    have hp := pow4_ge1 c.length
    simp only [wv, List.length_cons, pow_succ]
    rcases hd with rfl | rfl | rfl <;> dsimp [dv] <;> omega

theorem inv_unique (w : List dg) :
    ∀ (c : List dg) (s : Bool),
      w.length = c.length → ok s w → (∀ x ∈ c, pos012 x) → wv w = wv c → w = c := by
  induction w with
  | nil =>
    intro c _ hl _ _ _
    cases c with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons d w ih =>
    intro c s hl hok hc hv
    cases c with
    | nil => simp at hl
    | cons e c =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have he : pos012 e := hc e List.mem_cons_self
      have hc' : ∀ x ∈ c, pos012 x := fun x hx => hc x (List.mem_cons_of_mem e hx)
      have hok' : ∃ s', ok s' w := by
        unfold ok at hok ⊢
        cases d <;> dsimp [scan] at hok
        · exact ⟨true, hok⟩
        · exact ⟨true, hok⟩
        · exact ⟨true, hok⟩
        · exact ⟨s, hok⟩
        · cases s with
          | false => contradiction
          | true => exact ⟨false, hok⟩
      obtain ⟨s', hok'⟩ := hok'
      have U := wv_upper w s' hok'
      have L := wv_lower w
      obtain ⟨L2, U2⟩ := wv_pos012 c hc'
      have hp := pow4_ge1 c.length
      simp only [wv, hl] at hv U L
      have hde : d = e := by
        rcases he with rfl | rfl | rfl <;> cases d <;> cases s' <;> dsimp [dv] at hv U <;>
          first | rfl | omega
      subst hde
      congr 1
      exact ih c s' hl hok' hc' (by omega)

theorem all2_wv (m : ℕ) : 3 * wv (List.replicate m D2) = 2 * ((4 : ℤ) ^ m - 1) := by
  induction m with
  | zero => simp [wv]
  | succ m ih =>
    simp only [List.replicate_succ, wv, List.length_replicate, dv, pow_succ]
    omega

theorem all2_dec (ws : List dg) : (∀ d ∈ ws, d = D2) ∨ (∃ d, d ∈ ws ∧ d ≠ D2) := by
  induction ws with
  | nil => exact Or.inl (by intro d hd; simp at hd)
  | cons d ws ih =>
    rcases ih with ih | ⟨x, hx, hne⟩
    · by_cases hd : d = D2
      · subst hd
        exact Or.inl (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact ih x hx)
      · exact Or.inr ⟨d, List.mem_cons_self, hd⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem d hx, hne⟩

theorem all2_of (ws : List dg) (h : ∀ d ∈ ws, d = D2) : ws = List.replicate ws.length D2 := by
  induction ws with
  | nil => rfl
  | cons d ws ih =>
    have hd := h d List.mem_cons_self
    subst hd
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact ih (fun x hx => h x (List.mem_cons_of_mem D2 hx))

theorem rp_app {tp : top} {rout X : List dg} {tx1 : zF} {tp1 : top} {rout1 : List dg}
    (h1 : RP tp rout X tx1 tp1 rout1) :
    ∀ {Y : List dg} {tx2 : zF} {tp2 : top} {rout2 : List dg},
      RP tp1 rout1 Y tx2 tp2 rout2 →
      RP tp rout (X ++ Y) (tx2 ++ tx1) tp2 rout2 := by
  induction h1 with
  | RP_nil tp rout =>
    intro Y tx2 tp2 rout2 h2; simpa using h2
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    intro Y tx2 tp2 rout2 h2
    exact RP.RP_can tp rout d (ds ++ Y) (tx2 ++ tx) tp2 rout2 hd (ih h2)
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    intro Y tx2 tp2 rout2 h2
    exact RP.RP_fire tp rout dh (ds ++ Y) (tx2 ++ tx) tp2 rout2 hdh (ih h2)
  | RP_top ds tx tp' rout' _ ih =>
    intro Y tx2 tp2 rout2 h2
    exact RP.RP_top (ds ++ Y) (tx2 ++ tx) tp2 rout2 (ih h2)
  | RP_detach ds tx tp' rout' _ ih =>
    intro Y tx2 tp2 rout2 h2
    rw [← List.append_assoc]
    exact RP.RP_detach (ds ++ Y) (tx2 ++ tx) tp2 rout2 (ih h2)
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde h1 _ _ ih2 =>
    intro Y txa tpa routa h2
    simp only [← List.append_assoc]
    exact RP.RP_trig tp rout dh e (ds ++ Y) tx1 tp1 rout2 (txa ++ tx2) tpa routa htp hde h1 (ih2 h2)

theorem rp_copy (tp : top) (l : List dg) (h : count3 l = 0) :
    ∀ rout : List dg, RP tp rout l [] tp (l.reverse ++ rout) := by
  induction l with
  | nil => intro rout; simpa using RP.RP_nil tp rout
  | cons d l ih =>
    intro rout
    rcases dg3_dec d with hd | rfl
    · rw [count3_can d l hd] at h
      have h' := ih h (d :: rout)
      simpa [List.reverse_cons, List.append_assoc] using RP.RP_can tp rout d l [] tp (l.reverse ++
        d :: rout) hd h'
    · simp [count3] at h

theorem count3_repeat2 (n : ℕ) : count3 (List.replicate n D2) = 0 := by
  induction n <;> simp [List.replicate_succ, count3, *]

theorem count3_repeatm (n : ℕ) : count3 (List.replicate n Dm) = 0 := by
  induction n <;> simp [List.replicate_succ, count3, *]

def U (a c : ℕ) : List dg := List.replicate a D2 ++ [D3] ++ List.replicate c Dm

theorem rev_U (a c : ℕ) : (U a c).reverse = List.replicate c Dm ++ [D3] ++ List.replicate a D2 := by
  simp [U, List.reverse_append, List.append_assoc]

theorem rp_pre (tp : top) (l : List dg) (h : count3 l = 0) :
    ∀ {rout rest : List dg} {tx : zF} {tp' : top} {rout' : List dg},
      RP tp (l.reverse ++ rout) rest tx tp' rout' →
      RP tp rout (l ++ rest) tx tp' rout' := by
  induction l with
  | nil => intro rout rest tx tp' rout' hr; simpa using hr
  | cons d l ih =>
    intro rout rest tx tp' rout' hr
    rcases dg3_dec d with hd | rfl
    · rw [count3_can d l hd] at h
      apply RP.RP_can tp rout d (l ++ rest) tx tp' rout' hd
      apply ih h
      simpa [List.reverse_cons, List.append_assoc] using hr
    · simp [count3] at h

theorem repeat_snoc {α : Type*} (x : α) (n : ℕ) (l : List α) :
    List.replicate n x ++ x :: l = x :: (List.replicate n x ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem rp_wave (tp : top) (a c : ℕ) : RP tp [] (U (a + 1) c) [] tp (U a (c + 1)).reverse := by
  unfold U
  rw [List.append_assoc]
  apply rp_pre tp (List.replicate (a + 1) D2) (count3_repeat2 (a + 1))
  rw [List.append_nil, List.reverse_replicate]
  simp only [List.replicate_succ, List.cons_append, List.nil_append]
  apply RP.RP_fire tp (List.replicate a D2) D2 (List.replicate c Dm) [] tp (U a (c + 1)).reverse
    (Or.inr rfl)
  dsimp [sc]
  have heq : (U a (c + 1)).reverse = List.replicate c Dm ++ Dm :: D3 :: List.replicate a D2 := by
    rw [rev_U, List.replicate_succ, repeat_snoc]
    simp [List.append_assoc]
  rw [heq]
  simpa [List.reverse_replicate] using
    rp_copy tp (List.replicate c Dm) (count3_repeatm c) (Dm :: D3 :: List.replicate a D2)

theorem rev_lift (e : dg) (rout X : List dg) :
    (e :: (rout ++ X.reverse)).reverse = X ++ (e :: rout).reverse := by
  simp [List.reverse_cons, List.reverse_append, List.append_assoc]

def TR (ct : ℕ → zF) : ℕ → ℕ → zF
  | _, 0 => []
  | i, s + 1 => TR ct (i + 1) s ++ ct i ++ [1, 1, 1]

theorem TR_add (ct : ℕ → zF) (s1 : ℕ) :
    ∀ i s2 : ℕ, TR ct i (s1 + s2) = TR ct (i + s1) s2 ++ TR ct i s1 := by
  induction s1 with
  | zero => intro i s2; simp [TR]
  | succ s1 ih =>
    intro i s2
    rw [Nat.succ_add, TR, TR, ih (i + 1) s2]
    have h_eq : i + 1 + s1 = i + (s1 + 1) := by omega
    rw [h_eq]
    simp [List.append_assoc]

theorem rp_ctxg (ctx : ℕ → List dg) (ct : ℕ → zF) (n : ℕ)
    {tp : top} {r1 ds : List dg} {tx : zF} {tp' : top} {r2 : List dg}
    (hRP : RP tp r1 ds tx tp' r2)
    (hc : ∀ i < n, RP tp [] (ctx i) (ct i) tp (ctx (i + 1)).reverse)
    (hdt : dtop tp) (hok : ok false (r1.reverse ++ ds)) :
    ∃ s : ℕ, tx.length = 3 * s ∧
      ∀ i : ℕ, i + s ≤ n →
        RP tp (r1 ++ (ctx i).reverse) ds (TR ct i s) tp' (r2 ++ (ctx (i + s)).reverse) := by
  induction hRP with
  | RP_nil tp rout =>
    refine ⟨0, rfl, fun i _ => ?_⟩
    simpa [TR] using RP.RP_nil tp (rout ++ (ctx i).reverse)
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    obtain ⟨s, hs, ih'⟩ := ih hc hdt (by simpa [List.reverse_cons, List.append_assoc] using hok)
    exact ⟨s, hs, fun i hi => RP.RP_can tp (rout ++ (ctx i).reverse) d ds (TR ct i s) tp' (rout' ++
      (ctx (i + s)).reverse) hd (ih' i hi)⟩
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    have hok' : ok false ((Dm :: sc dh :: rout).reverse ++ ds) := by
      rw [rev_two, List.append_assoc]
      simpa [List.append_assoc] using ok_fire false rout.reverse dh ds hdh hok0
    obtain ⟨s, hs, ih'⟩ := ih hc hdt hok'
    exact ⟨s, hs, fun i hi => RP.RP_fire tp (rout ++
      (ctx i).reverse) dh ds (TR ct i s) tp' (rout' ++ (ctx (i + s)).reverse) hdh (ih' i hi)⟩
  | RP_top ds _ _ _ _ _ => unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_detach ds _ _ _ _ _ => unfold ok at hok; dsimp [scan] at hok; contradiction
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde h1 _ ih1 ih2 =>
    have he : e = sc dh := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hdh : dh = Dm ∨ dh = D1 := by rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hok0 : ok false (rout.reverse ++ [dh, D3] ++ ds) := by
      simpa [List.reverse_cons, List.append_assoc] using hok
    have hs : ok false (rout.reverse ++ [e, Dm] ++ ds) := by
      rw [he]; exact ok_trig false rout.reverse dh ds hdh hok0
    have hs1 : ok false (([] : List dg).reverse ++ (e :: rout).reverse) := by
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons]
      apply ok_prefix false (rout.reverse ++ [e]) (Dm :: ds)
      simpa [List.append_assoc] using hs
    have hs_mono : ok false (([] : List dg).reverse ++ (e :: rout).reverse ++ (Dm :: ds)) := by
      simpa [List.reverse_cons, List.append_assoc] using hs
    obtain ⟨htp_eq, hs2⟩ := rp_mono h1 hdt (Dm :: ds) hs_mono
    subst tp1
    obtain ⟨s1, hl1, ih1'⟩ := ih1 hc hdt hs1
    obtain ⟨s2, hl2, ih2'⟩ := ih2 hc hdt hs2
    refine ⟨s1 + s2 + 1, by simp [hl1, hl2]; omega, fun i hi => ?_⟩
    have hTR : TR ct i (s1 + s2 + 1) =
      TR ct (i + 1 + s1) s2 ++ (TR ct (i + 1) s1 ++ ct i) ++ [1, 1, 1] := by
      change TR ct (i + 1) (s1 + s2) ++ ct i ++ [1, 1, 1] = _
      rw [TR_add]
      simp [List.append_assoc]
    have hidx : i + (s1 + s2 + 1) = i + 1 + s1 + s2 := by omega
    rw [hTR, hidx, List.cons_append]
    apply RP.RP_trig tp (rout ++ (ctx i).reverse) dh e ds (TR ct (i + 1) s1 ++ ct i) tp
      (rout2 ++ (ctx (i + 1 + s1)).reverse) (TR ct (i + 1 + s1) s2) tp'
      (rout' ++ (ctx (i + 1 + s1 + s2)).reverse) htp hde
    · rw [rev_lift]
      exact rp_app (hc i (by omega)) (ih1' (i + 1) (by omega))
    · exact ih2' (i + 1 + s1) (by omega)

inductive IInc (tp : top) : List dg → dg → List dg → dg → zF → Prop where
  | II_fast (ws : List dg) (d0 : dg) :
      d0 = D0 ∨ d0 = D2 → IInc tp ws d0 ws (sc d0) []
  | II_low1 (t : dg) (ts : List dg) (tx : zF) (rout : List dg) :
      RP tp [] (t :: ts) tx tp rout →
      IInc tp (t :: ts) D1 rout.reverse D2 (tx ++ [1, 1, 1])
  | II_low3 (t : dg) (ts : List dg) (tx : zF) (d1 : dg) (rest : List dg) :
      d1 = D0 ∨ d1 = D2 →
      RP tp [] (t :: ts) tx tp (d1 :: rest) →
      IInc tp (t :: ts) D3 (rest.reverse ++ [sc d1]) D0 (tx ++ [1, 1, 1])
  | II_trans (t : dg) (ts : List dg) (tx : zF) (d1 e : dg) (rest : List dg) (tx2 : zF)
    (rout2 : List dg) :
      (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2) →
      RP tp [] (t :: ts) tx tp (d1 :: rest) →
      RP tp [] (e :: rest).reverse tx2 tp rout2 →
      IInc tp (t :: ts) D3 rout2.reverse D0 (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1])

theorem rev_lift2 (rout X : List dg) : (rout ++ X.reverse).reverse = X ++ rout.reverse := by
  simp [List.reverse_append]

theorem II_low1' (tp : top) (ws : List dg) (tx : zF) (rout : List dg)
    (h : ws ≠ []) (hr : RP tp [] ws tx tp rout) :
    IInc tp ws D1 rout.reverse D2 (tx ++ [1, 1, 1]) := by
  cases ws with
  | nil => contradiction
  | cons t ts => exact IInc.II_low1 t ts tx rout hr

theorem II_low3' (tp : top) (ws : List dg) (tx : zF) (d1 : dg) (rest : List dg)
    (h : ws ≠ []) (hd1 : d1 = D0 ∨ d1 = D2) (hr : RP tp [] ws tx tp (d1 :: rest)) :
    IInc tp ws D3 (rest.reverse ++ [sc d1]) D0 (tx ++ [1, 1, 1]) := by
  cases ws with
  | nil => contradiction
  | cons t ts => exact IInc.II_low3 t ts tx d1 rest hd1 hr

theorem II_trans' (tp : top) (ws : List dg) (tx : zF) (d1 e : dg) (rest : List dg) (tx2 : zF) (rout2
: List dg)
    (h : ws ≠ []) (hde : (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2))
    (hr : RP tp [] ws tx tp (d1 :: rest)) (hr2 : RP tp [] (e :: rest).reverse tx2 tp rout2) :
    IInc tp ws D3 rout2.reverse D0 (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1]) := by
  cases ws with
  | nil => contradiction
  | cons t ts => exact IInc.II_trans t ts tx d1 e rest tx2 rout2 hde hr hr2

theorem app_cons_nn {α : Type*} (X : List α) (t : α) (ts : List α) : X ++ t :: ts ≠ [] := by
  cases X <;> simp

theorem iinc_liftg (ctx : ℕ → List dg) (ct : ℕ → zF) (n : ℕ)
    {tp : top} {Xw : List dg} {d0 : dg} {Xw' : List dg} {d0' : dg} {g : zF}
    (hI : IInc tp Xw d0 Xw' d0' g)
    (hc : ∀ i < n, RP tp [] (ctx i) (ct i) tp (ctx (i + 1)).reverse)
    (hdt : dtop tp) (hinv : Inv Xw d0) :
    ∃ k : ℕ, g.length = 3 * k ∧
      (d0 = D0 ∨ d0 = D2 → k = 0) ∧
      (d0 = D1 ∨ d0 = D3 → 1 ≤ k) ∧
      ∀ i : ℕ, i + k ≤ n → IInc tp (ctx i ++ Xw) d0 (ctx (i + k) ++ Xw') d0' (TR ct i k) := by
  rcases hI with ⟨_, _, hd0⟩ | ⟨t, ts, tx, rout, hr⟩ | ⟨t, ts, tx, d1, rest, hd1, hr⟩ |
    ⟨t, ts, tx, d1, e, rest, tx2, rout2, hde, hr, hr2⟩
  · refine ⟨0, rfl, fun _ => rfl, ?_, fun i _ => ?_⟩
    · rcases hd0 with rfl | rfl <;> intro h <;> rcases h with h | h <;> contradiction
    · simpa [TR] using IInc.II_fast (ctx i ++ Xw) d0 hd0
  · have h0 : ok false (([] : List dg).reverse ++ (t :: ts)) := by
      exact ok_prefix false (t :: ts) [lowc D1] hinv
    obtain ⟨s, hs, hl⟩ := rp_ctxg ctx ct n hr hc hdt h0
    refine ⟨s + 1, by simp [hs]; omega, by intro h; rcases h with h | h <;>
      contradiction, by omega, fun i hi => ?_⟩
    have hrev : ctx (i + (s + 1)) ++ rout.reverse = (rout ++ (ctx (i + 1 + s)).reverse).reverse :=
      by
      rw [rev_lift2]; congr 2; omega
    rw [hrev]
    change IInc tp (ctx i ++ t :: ts) D1 (rout ++ (ctx (i + 1 + s)).reverse).reverse D2
      ((TR ct (i + 1) s ++ ct i) ++ [1, 1, 1])
    apply II_low1' tp (ctx i ++ t :: ts) (TR ct (i + 1) s ++ ct i) (rout ++
      (ctx (i + 1 + s)).reverse)
      (app_cons_nn (ctx i) t ts)
    exact rp_app (hc i (by omega)) (hl (i + 1) (by omega))
  · have h0 : ok false (([] : List dg).reverse ++ (t :: ts)) := by
      exact ok_prefix false (t :: ts) [lowc D3] hinv
    obtain ⟨s, hs, hl⟩ := rp_ctxg ctx ct n hr hc hdt h0
    refine ⟨s + 1, by simp [hs]; omega, by intro h; rcases h with h | h <;>
      contradiction, by omega, fun i hi => ?_⟩
    have hrev : ctx (i + (s + 1)) ++ (rest.reverse ++ [sc d1]) =
        (rest ++ (ctx (i + 1 + s)).reverse).reverse ++ [sc d1] := by
      rw [rev_lift2, List.append_assoc]; congr 2; omega
    rw [hrev]
    change IInc tp (ctx i ++ t :: ts) D3 ((rest ++ (ctx (i + 1 + s)).reverse).reverse ++ [sc d1]) D0
      ((TR ct (i + 1) s ++ ct i) ++ [1, 1, 1])
    apply II_low3' tp (ctx i ++ t :: ts) (TR ct (i + 1) s ++ ct i) d1 (rest ++
      (ctx (i + 1 + s)).reverse)
      (app_cons_nn (ctx i) t ts) hd1
    exact rp_app (hc i (by omega)) (hl (i + 1) (by omega))
  · have h0 : ok false (([] : List dg).reverse ++ (t :: ts)) := by
      exact ok_prefix false (t :: ts) [lowc D3] hinv
    obtain ⟨s, hs, hl⟩ := rp_ctxg ctx ct n hr hc hdt h0
    obtain ⟨_, hm⟩ := rp_mono hr hdt [D3] (by simpa [Inv, lowc] using hinv)
    have hm0 : ok false (rest.reverse ++ [d1, D3] ++ []) := by
      simpa [List.reverse_cons, List.append_assoc] using hm
    have he : e = sc d1 := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hd1 : d1 = Dm ∨ d1 = D1 := by rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have h2 : ok false (([] : List dg).reverse ++ (e :: rest).reverse) := by
      simp only [List.reverse_nil, List.nil_append, List.reverse_cons]
      apply ok_prefix false (rest.reverse ++ [e]) [Dm]
      rw [he]
      simpa [List.append_assoc] using ok_trig false rest.reverse d1 [] hd1 hm0
    obtain ⟨s2, hs2, hl2⟩ := rp_ctxg ctx ct n hr2 hc hdt h2
    refine ⟨(s + 1) + (s2 + 1), by simp [hs, hs2]; omega,
      by intro h; rcases h with h | h <;> contradiction, by omega, fun i hi => ?_⟩
    rw [TR_add]
    have hrev : ctx (i + (s + 1 + (s2 + 1))) ++ rout2.reverse =
        (rout2 ++ (ctx (i + 1 + s + 1 + s2)).reverse).reverse := by
      rw [rev_lift2]; congr 2; omega
    have hidx : i + (s + 1) = i + 1 + s := by omega
    rw [hrev, hidx]
    change IInc tp (ctx i ++ t :: ts) D3 (rout2 ++ (ctx (i + 1 + s + 1 + s2)).reverse).reverse D0
      (((TR ct (i + 1 + s + 1) s2 ++ ct (i + 1 + s)) ++ [1, 1, 1]) ++
        ((TR ct (i + 1) s ++ ct i) ++ [1, 1, 1]))
    have h_assoc :
        ((TR ct (i + 1 + s + 1) s2 ++ ct (i + 1 + s)) ++ [1, 1, 1]) ++
          ((TR ct (i + 1) s ++ ct i) ++ [1, 1, 1]) =
        (TR ct (i + 1 + s + 1) s2 ++ ct (i + 1 + s)) ++ [1, 1, 1] ++
          (TR ct (i + 1) s ++ ct i) ++ [1, 1, 1] := by
      simp [List.append_assoc]
    rw [h_assoc]
    apply II_trans' tp (ctx i ++ t :: ts) (TR ct (i + 1) s ++ ct i) d1 e
      (rest ++ (ctx (i + 1 + s)).reverse) (TR ct (i + 1 + s + 1) s2 ++ ct (i + 1 + s))
      (rout2 ++ (ctx (i + 1 + s + 1 + s2)).reverse) (app_cons_nn (ctx i) t ts) hde
    · exact rp_app (hc i (by omega)) (hl (i + 1) (by omega))
    · rw [rev_lift]
      exact rp_app (hc (i + 1 + s) (by omega)) (hl2 (i + 1 + s + 1) (by omega))

def ctxW (a i : ℕ) : List dg := U (a - i) i

theorem ctxW_ok (tp : top) (a i : ℕ) (h : i < a) :
    RP tp [] (ctxW a i) [] tp (ctxW a (i + 1)).reverse := by
  unfold ctxW
  have hsub : a - i = (a - (i + 1)) + 1 := by omega
  rw [hsub]
  exact rp_wave tp (a - (i + 1)) i

theorem ones_sides (l : side) (a b : ℕ) :
    l <~ (([1] : zF) ^ a) <~ (([1] : zF) ^ b) = l <~ (([1] : zF) ^ (b + a)) := by
  rw [side_app, ← lpow_add]

theorem ok_swap_stop (s : Bool) (X : List dg) (d e : dg)
    (_hd : d = Dm ∨ d = D0 ∨ d = D1) (he : e = Dm ∨ e = D0 ∨ e = D1)
    (h : ok s (X ++ [d])) : ok s (X ++ [e]) := by
  apply ok_stop s X e he
  exact ok_prefix s X [d] h

theorem ok_low3_0 (s : Bool) (X : List dg) (h : ok s (X ++ [D0, D3])) : ok s (X ++ [D1, D0]) := by
  obtain ⟨s0, hE, _⟩ := ok_app_l s X [D0, D3] h
  apply ok_app_r s X s0 [D1, D0] hE
  unfold ok; simp [scan]

theorem ok_low3_2 (s : Bool) (X : List dg) (h : ok s (X ++ [D2, D3])) : ok s (X ++ [D3, D0]) := by
  obtain ⟨s0, hE, h0⟩ := ok_app_l s X [D2, D3] h
  apply ok_app_r s X s0 [D3, D0] hE
  unfold ok at h0 ⊢
  cases s0 <;> dsimp [scan] at h0 ⊢ <;> first | decide | contradiction

theorem wv_snoc (ws : List dg) (d : dg) : wv (ws ++ [d]) = 4 * wv ws + dv d := by
  rw [wv_app]; simp [wv]; ring

theorem lpow1_length (k : ℕ) : (([1] : zF) ^ k).length = k := by
  simp [lpow_length]

theorem iinc_exists {tp : top} (ws : List dg) (d0 : dg)
    (hdt : dtop tp) (hI : Inv ws d0) (hd0 : d0 ≠ Dm)
    (hc : d0 = D1 → ∃ d, d ∈ ws ∧ d ≠ D2) :
    ∃ ws' d0' N,
      IInc tp ws d0 ws' d0' (([1] : zF) ^ N) ∧
      Inv ws' d0' ∧ d0' ≠ Dm ∧
      ws'.length = ws.length ∧
      wv (ws' ++ [d0']) = wv (ws ++ [d0]) + 1 ∧
      N + cls (ws' ++ [d0']) = cls (ws ++ [d0]) + 2 := by
  cases d0 with
  | Dm => contradiction
  | D0 =>
    refine ⟨ws, D1, 0, IInc.II_fast ws D0 (Or.inl rfl), ?_, by decide, rfl, ?_, ?_⟩
    · unfold Inv at hI ⊢; dsimp [lowc] at hI ⊢
      exact ok_swap_stop false ws D0 D1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hI
    · simp [wv_snoc, dv]
    · simp [cls_app, cls, cl]
  | D1 =>
    obtain ⟨d, hin, hne⟩ := hc rfl
    cases ws with
    | nil => simp at hin
    | cons t ts =>
      have h0 : ok false (([] : List dg).reverse ++ (t :: ts)) := by
        exact ok_prefix false (t :: ts) [lowc D1] hI
      obtain ⟨tx, rout, hr⟩ :=
        rp_exists hdt (t :: ts).length (count3 (t :: ts)) (t :: ts).length [] (t :: ts)
          (by simp) (le_refl _) (le_refl _) h0
      obtain ⟨L1, C1, V1, k, rfl⟩ := rp_meas hr hdt h0
      refine ⟨rout.reverse, D2, k + 3, ?_, ?_, by decide, ?_, ?_, ?_⟩
      · rw [lpow_add]; exact IInc.II_low1 t ts (([1] : zF) ^ k) rout hr
      · exact ok_after_pass hr hdt (by simpa using h0) ⟨d, hin, hne⟩
      · simp [L1]
      · simp only [List.reverse_nil, List.nil_append] at V1
        rw [wv_snoc, wv_snoc (t :: ts) D1, V1]
        dsimp [dv]; omega
      · rw [lpow1_length] at C1
        simp only [cls_app, cls_rev, cls, cl] at C1 ⊢
        omega
  | D2 =>
    refine ⟨ws, D3, 0, IInc.II_fast ws D2 (Or.inr rfl), hI, by decide, rfl, ?_, ?_⟩
    · simp [wv_snoc, dv]; omega
    · simp [cls_app, cls, cl]
  | D3 =>
    cases ws with
    | nil =>
      unfold Inv ok at hI; dsimp [lowc, scan] at hI; contradiction
    | cons t ts =>
      have h0 : ok false (([] : List dg).reverse ++ (t :: ts)) := by
        exact ok_prefix false (t :: ts) [lowc D3] hI
      obtain ⟨tx, rout, hr⟩ :=
        rp_exists hdt (t :: ts).length (count3 (t :: ts)) (t :: ts).length [] (t :: ts)
          (by simp) (le_refl _) (le_refl _) h0
      obtain ⟨_, hm⟩ := rp_mono hr hdt [D3] (by simpa [Inv, lowc] using hI)
      obtain ⟨L1, C1, V1, k, rfl⟩ := rp_meas hr hdt h0
      cases rout with
      | nil => simp at L1
      | cons d1 rest =>
        simp only [List.reverse_nil, List.nil_append, List.reverse_cons] at V1
        have hm0 : ok false (rest.reverse ++ [d1, D3] ++ []) := by
          simpa [List.reverse_cons, List.append_assoc] using hm
        rw [lpow1_length] at C1
        simp only [cls] at C1
        have hd1_cases : (d1 = Dm ∨ d1 = D1) ∨ (d1 = D0 ∨ d1 = D2) ∨ d1 = D3 := by
          cases d1 <;> simp
        rcases hd1_cases with hde | hd1 | rfl
        · have hs : ok false (rest.reverse ++ [sc d1, Dm] ++ []) :=
            ok_trig false rest.reverse d1 [] hde hm0
          have h2 : ok false (([] : List dg).reverse ++ (sc d1 :: rest).reverse) := by
            simp only [List.reverse_nil, List.nil_append, List.reverse_cons]
            apply ok_prefix false (rest.reverse ++ [sc d1]) [Dm]
            simpa [List.append_assoc] using hs
          obtain ⟨tx2, rout2, hr2⟩ :=
            rp_exists hdt (sc d1 :: rest).reverse.length (count3 (sc d1 :: rest).reverse)
              (sc d1 :: rest).reverse.length [] (sc d1 :: rest).reverse
              (by simp) (le_refl _) (le_refl _) h2
          obtain ⟨_, hm2⟩ := rp_mono hr2 hdt [] (by simpa using h2)
          simp only [List.append_nil] at hm2
          obtain ⟨L2, C2, V2, k2, rfl⟩ := rp_meas hr2 hdt h2
          refine ⟨rout2.reverse, D0, k2 + 3 + k + 3, ?_, ?_, by decide, ?_, ?_⟩
          · have hpow : (([1] : zF) ^ (k2 + 3 + k + 3)) =
                (([1] : zF) ^ k2) ++ [1, 1, 1] ++ (([1] : zF) ^ k) ++ [1, 1, 1] := by
              simp only [lpow_add, List.append_assoc]; rfl
            rw [hpow]
            apply IInc.II_trans t ts (([1] : zF) ^ k) d1 (sc d1) rest
              (([1] : zF) ^ k2) rout2 _ hr hr2
            rcases hde with rfl | rfl <;> simp [sc]
          · exact ok_stop false rout2.reverse D0 (Or.inr (Or.inl rfl)) hm2
          · simp only [List.length_reverse, List.length_nil, List.length_cons,
              Nat.zero_add] at L1 L2 ⊢
            omega
          · rw [lpow1_length, cls_rev] at C2
            simp only [List.reverse_nil, List.nil_append, List.reverse_cons] at V2
            rcases hde with rfl | rfl <;> {
              rw [wv_snoc] at V1 V2
              refine ⟨by rw [wv_snoc, wv_snoc (t :: ts) D3, V2]; dsimp [sc, dv] at V1 V2 ⊢; omega,
                ?_⟩
              dsimp [cls, cl, sc] at C1 C2 ⊢
              simp only [cls_app, cls_rev, cls, cl]
              omega
            }
        · refine ⟨rest.reverse ++ [sc d1], D0, k + 3, ?_, ?_, by decide, ?_, ?_⟩
          · rw [lpow_add]; exact IInc.II_low3 t ts (([1] : zF) ^ k) d1 rest hd1 hr
          · unfold Inv; dsimp [lowc]; rw [List.append_assoc]
            rcases hd1 with rfl | rfl
            · exact ok_low3_0 false rest.reverse (by simpa [List.append_assoc] using hm0)
            · exact ok_low3_2 false rest.reverse (by simpa [List.append_assoc] using hm0)
          · simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
              Nat.zero_add] at L1 ⊢
            omega
          · rcases hd1 with rfl | rfl <;> {
              rw [wv_snoc] at V1
              refine ⟨by rw [wv_snoc, wv_snoc, wv_snoc (t :: ts) D3]; dsimp [sc, dv] at V1 ⊢; omega,
                ?_⟩
              dsimp [sc, cl] at C1 ⊢
              simp only [cls_app, cls_rev, cls, cl]
              omega
            }
        · exact False.elim (ok_33 false rest.reverse [] hm0)

theorem wv_dm (k : ℕ) : 3 * wv (List.replicate k Dm) = -((4 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp [wv]
  | succ k ih =>
    simp only [List.replicate_succ, wv, List.length_replicate, dv, pow_succ]
    omega

theorem cls_dm (k : ℕ) : cls (List.replicate k Dm) = 7 * k := by
  induction k with
  | zero => simp [cls]
  | succ k ih => simp only [List.replicate_succ, cls, cl, ih]; omega

theorem lv_dm (k : ℕ) (w : List dg) : lv (List.replicate k Dm ++ w) = lv w := by
  unfold lv
  rw [wv_app, List.length_append, List.length_replicate, pow_add]
  have h := wv_dm k
  calc 3 * (wv (List.replicate k Dm) * (4 : ℤ) ^ w.length + wv w) + (4 : ℤ) ^ k * (4 : ℤ) ^ w.length
    _ = (3 * wv (List.replicate k Dm) + (4 : ℤ) ^ k) * (4 : ℤ) ^ w.length + 3 * wv w := by ring
    _ = (-((4 : ℤ) ^ k - 1) + (4 : ℤ) ^ k) * (4 : ℤ) ^ w.length + 3 * wv w := by rw [h]
    _ = 3 * wv w + (4 : ℤ) ^ w.length := by ring

theorem lv_snoc (w : List dg) (d : dg) : lv (w ++ [d]) = 4 * lv w + 3 * dv d := by
  unfold lv
  rw [wv_snoc, List.length_append, List.length_singleton, pow_succ]
  ring

theorem pow4_mono (a b : ℕ) (h : a ≤ b) : (4 : ℤ) ^ a ≤ (4 : ℤ) ^ b := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih => rw [pow_succ]; have := pow4_ge1 m; omega

theorem inv_unique2 (e : ℕ) :
    ∀ (w c : List dg) (s : Bool),
      w.length = e + c.length →
      ok s w →
      (∀ x ∈ c, pos012 x) →
      wv w = wv (List.replicate e Dm ++ c) →
      w = List.replicate e Dm ++ c := by
  induction e with
  | zero =>
    intro w c s hl hok hc hv
    simpa using inv_unique w c s (by simpa using hl) hok hc (by simpa using hv)
  | succ e ih =>
    intro w c s hl hok hc hv
    cases w with
    | nil => simp at hl; omega
    | cons d w =>
      simp only [List.length_cons] at hl
      have hl' : w.length = e + c.length := by omega
      have hE : 3 * wv (List.replicate e Dm ++ c) =
        (4 : ℤ) ^ c.length - (4 : ℤ) ^ w.length + 3 * wv c := by
        rw [hl', pow_add, wv_app]
        have hdm := wv_dm e
        calc 3 * (wv (List.replicate e Dm) * (4 : ℤ) ^ c.length + wv c)
          _ = (3 * wv (List.replicate e Dm)) * (4 : ℤ) ^ c.length + 3 * wv c := by ring
          _ = -((4 : ℤ) ^ e - 1) * (4 : ℤ) ^ c.length + 3 * wv c := by rw [hdm]
          _ = (4 : ℤ) ^ c.length - (4 : ℤ) ^ e * (4 : ℤ) ^ c.length + 3 * wv c := by ring
      have hLn : (List.replicate e Dm ++ c).length = w.length := by simp [hl']
      have L := wv_lower w
      obtain ⟨_, U2⟩ := wv_pos012 c hc
      have hP : (4 : ℤ) ^ c.length ≤ (4 : ℤ) ^ w.length := pow4_mono c.length w.length (by omega)
      simp only [List.replicate_succ, List.cons_append, wv, hLn] at hv
      have hd : d = Dm := by
        cases d <;> dsimp [dv] at hv <;> first | rfl | omega
      subst hd
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      apply ih w c true hl' _ hc (by dsimp [dv] at hv; omega)
      unfold ok at hok ⊢; dsimp [scan] at hok; exact hok

def par : dg → Bool
  | D1 | D3 => true
  | _ => false

theorem iinc_par {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF}
    (h : IInc tp ws d0 ws' d0' g) : par d0' = !par d0 := by
  rcases h with ⟨ws, d0, rfl | rfl⟩ | _ | _ | _ <;> rfl

theorem iinc_nil {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF}
    (h : IInc tp ws d0 ws' d0' g) (hg : g = []) : ws' = ws := by
  rcases h with ⟨ws, d0, _⟩ | _ | _ | _
  · rfl
  · simp at hg
  · simp at hg
  · simp at hg

theorem ok_dm (k : ℕ) (l : List dg) (h : ok true l) : ok true (List.replicate k Dm ++ l) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    unfold ok at ih ⊢
    simp only [List.replicate_succ, List.cons_append, scan]
    exact ih

theorem inv_dm (k : ℕ) (L : List dg) (d : dg) (h : Inv L d) : Inv (List.replicate k Dm ++ L) d := by
  unfold Inv at h ⊢
  cases k with
  | zero => simpa using h
  | succ k =>
    rw [List.append_assoc]
    unfold ok
    simp only [List.replicate_succ, List.cons_append, scan]
    exact ok_dm k (L ++ [lowc d]) (ok_mono (L ++ [lowc d]) h)

inductive VRun (tp : top) : List dg → dg → ℕ → List dg → dg → ℕ → Prop where
  | VR0 (L : List dg) (d0 : dg) : VRun tp L d0 0 L d0 0
  | VRS (L : List dg) (d0 : dg) (L1 : List dg) (d1 : dg) (k n : ℕ) (L2 : List dg) (d2 : dg)
    (K : ℕ) :
      IInc tp L d0 L1 d1 (([1] : zF) ^ (3 * k)) →
      Inv L d0 →
      L1.length = L.length →
      wv (L1 ++ [d1]) = wv (L ++ [d0]) + 1 →
      3 * k + cls (L1 ++ [d1]) = cls (L ++ [d0]) + 2 →
      VRun tp (List.replicate k Dm ++ L1) d1 n L2 d2 K →
      VRun tp L d0 (n + 1) L2 d2 (k + K)

theorem vrun_meas {tp : top} {L : List dg} {d0 : dg} {n : ℕ} {L' : List dg} {d0' : dg} {K : ℕ}
    (h : VRun tp L d0 n L' d0' K) :
    L'.length = L.length + K ∧
    lv (L' ++ [d0']) = lv (L ++ [d0]) + 3 * (n : ℤ) ∧
    cls (L' ++ [d0']) + 3 * K = cls (L ++ [d0]) + 2 * n + 7 * K ∧
    par d0' = xor (par d0) ( decide (n % 2 = 1) ) := by
  induction h with
  | VR0 L d0 =>
    refine ⟨by omega, by simp, by omega, ?_⟩
    cases par d0 <;> rfl
  | VRS L d0 L1 d1 k n L2 d2 K hI hIv hl hv hc _ ih =>
    obtain ⟨ihl, ihv, ihc, ihp⟩ := ih
    rw [List.append_assoc, lv_dm] at ihv
    rw [List.append_assoc, cls_app (List.replicate k Dm) (L1 ++ [d1]), cls_dm] at ihc
    rw [List.length_append, List.length_replicate, hl] at ihl
    have hE : lv (L1 ++ [d1]) = lv (L ++ [d0]) + 3 := by
      unfold lv;
      rw [hv, List.length_append, List.length_append, List.length_singleton, List.length_singleton,
        hl]; ring
    refine ⟨by omega, by push_cast; omega, by omega, ?_⟩
    rw [ihp, iinc_par hI]
    have h_parity : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [Nat.add_mod, hn]
    rw [h_parity]
    cases par d0 <;> cases decide (n % 2 = 1) <;> rfl

theorem vrun_exists {tp : top} (hdt : dtop tp) :
    ∀ (n : ℕ) (L : List dg) (d0 : dg),
      Inv L d0 → d0 ≠ Dm → (∃ d, d ∈ L ∧ d ≠ D2) →
      ∃ L' d0' K, VRun tp L d0 n L' d0' K ∧ Inv L' d0' ∧ d0' ≠ Dm ∧ (∃ d, d ∈ L' ∧ d ≠ D2) := by
  intro n
  induction n with
  | zero =>
    intro L d0 hI hd0 hx
    exact ⟨L, d0, 0, VRun.VR0 L d0, hI, hd0, hx⟩
  | succ n ih =>
    intro L d0 hI hd0 hx
    obtain ⟨L1, d1, N, hII, hI1, hd1, hl, hv, hc⟩ := iinc_exists L d0 hdt hI hd0 (fun _ => hx)
    obtain ⟨k, hk, _⟩ := iinc_liftg (ctxW 0) (fun _ => []) 0 hII (by intro _ h; omega) hdt hI
    rw [lpow1_length] at hk
    subst hk
    have hx1 : ∃ d, d ∈ List.replicate k Dm ++ L1 ∧ d ≠ D2 := by
      cases k with
      | zero =>
        rw [iinc_nil hII rfl]
        simpa using hx
      | succ k =>
        exact ⟨Dm, by simp [List.replicate_succ], by decide⟩
    obtain ⟨L', d0', K, hR, hI', hd', hx'⟩ :=
      ih (List.replicate k Dm ++ L1) d1 (inv_dm k L1 d1 hI1) hd1 hx1
    exact ⟨L', d0', k + K, VRun.VRS L d0 L1 d1 k n L' d0' K hII hI hl hv hc hR, hI', hd', hx'⟩

theorem lv_upper (w : List dg) (n : ℕ) (h : ok false w) (hn : w.length ≤ n) :
    lv w ≤ 3 * (4 : ℤ) ^ n - 2 := by
  have U := wv_upper w false h
  dsimp at U
  have hp := pow4_mono w.length n hn
  unfold lv
  omega

theorem low_unique (L : List dg) (d : dg) (c : List dg) (y : dg)
    (hI : Inv L d) (hd : d ≠ Dm) (hy : y ≠ Dm)
    (hc : ∀ x ∈ c, pos012 x) (hl : c.length ≤ L.length)
    (hv : lv (L ++ [d]) = lv (c ++ [y])) :
    L = List.replicate (L.length - c.length) Dm ++ c ∧ d = y := by
  have hEv : lv (L ++ [d]) = lv ((List.replicate (L.length - c.length) Dm ++ c) ++ [y]) := by
    rw [List.append_assoc, lv_dm]; exact hv
  have hLe : (L ++ [d]).length = ((List.replicate (L.length - c.length) Dm ++ c) ++ [y]).length :=
    by
    simp; omega
  unfold lv at hEv
  rw [hLe, wv_snoc L, wv_snoc (List.replicate (L.length - c.length) Dm ++ c)] at hEv
  have hdy : d = y := by
    cases d <;> cases y <;> dsimp [dv] at hEv <;> first | rfl | contradiction | omega
  subst hdy
  refine ⟨?_, rfl⟩
  apply inv_unique2 (L.length - c.length) L c false (by omega)
    (ok_prefix false L [lowc d] hI) hc (by omega)

theorem lv_app (X Y : List dg) : lv (X ++ Y) = (lv X - 1) * (4 : ℤ) ^ Y.length + lv Y := by
  unfold lv
  rw [wv_app, List.length_append, pow_add]
  ring

theorem lv_rep2 (j : ℕ) : lv (List.replicate j D2) = 3 * (4 : ℤ) ^ j - 2 := by
  unfold lv
  rw [List.length_replicate, all2_wv]
  ring

theorem cls_rep2 (j : ℕ) : cls (List.replicate j D2) = 7 * j := by
  induction j with
  | zero => simp [cls]
  | succ j ih => simp only [List.replicate_succ, cls, cl, ih]; omega

theorem lv_x3 (x : List dg) (j : ℕ) :
    lv (x ++ List.replicate j D2 ++ [D1, D3]) =
      (lv x - 1) * (16 * (4 : ℤ) ^ j) + 48 * (4 : ℤ) ^ j - 11 := by
  rw [List.append_assoc, lv_app x, lv_app (List.replicate j D2), lv_rep2]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have h37 : lv [D1, D3] = 37 := by rfl
  rw [h37, pow_add]
  ring

theorem pos012_repeat2 (j : ℕ) : ∀ x ∈ List.replicate j D2, pos012 x := by
  intro x hx
  rw [List.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩
  exact Or.inr (Or.inr rfl)

theorem vrun_top {tp : top} {n : ℕ} {c L' : List dg} {d0' : dg} {K : ℕ}
    (hR : VRun tp [Dm] D2 n L' d0' K) (hI : Inv L' d0') (hd : d0' ≠ Dm)
    (hc : ∀ x ∈ c, pos012 x)
    (hlv : lv (c ++ [D3]) = 10 + 3 * (n : ℤ))
    (hb : 3 * (4 : ℤ) ^ c.length - 2 < 10 + 3 * (n : ℤ)) :
    L' = List.replicate ((K + 1) - c.length) Dm ++ c ∧
    d0' = D3 ∧
    c.length ≤ K + 1 ∧
    7 * ((K + 1) - c.length) + cls c + 9 + 3 * K = 14 + 2 * n + 7 * K := by
  obtain ⟨hl, hv, hcl, _⟩ := vrun_meas hR
  simp only [List.length_singleton] at hl
  have hlv' : lv (L' ++ [d0']) = 10 + 3 * (n : ℤ) := by
    have h10 : lv ([Dm] ++ [D2]) = 10 := by rfl
    omega
  have hlen : c.length ≤ L'.length := by
    by_contra hgt
    have U := lv_upper (L' ++ [d0']) c.length (Inv_word L' d0' hI) (by simp; omega)
    omega
  obtain ⟨hEL, rfl⟩ := low_unique L' d0' c D3 hI hd (by decide) hc hlen (by omega)
  have hl' : L'.length = K + 1 := by omega
  rw [hl'] at hEL hlen
  refine ⟨hEL, rfl, hlen, ?_⟩
  rw [hEL, List.append_assoc, cls_app, cls_dm, cls_app] at hcl
  simp only [cls, cl, List.cons_append, List.nil_append] at hcl
  omega

def is3 : dg → Bool
  | D3 => true
  | _ => false

def sv : Bool → List dg → Bool
  | _, [] => true
  | p, d :: l => (if p then match d with | D2 | D3 => false | _ => true else true) && sv (is3 d) l

def s3m : List dg → Bool
  | [] => true
  | D3 :: Dm :: l => s3m (Dm :: l)
  | D3 :: _ => false
  | _ :: l => s3m l

def lst : Bool → List dg → Bool
  | p, [] => p
  | _, d :: l => lst (is3 d) l

theorem sv_app (p : Bool) (X Y : List dg) : sv p (X ++ Y) = (sv p X && sv (lst p X) Y) := by
  induction X generalizing p with
  | nil => simp [sv, lst]
  | cons d X ih => simp [sv, lst, ih, Bool.and_assoc]

theorem sv_mono (l : List dg) (h : sv true l = true) : sv false l = true := by
  cases l with
  | nil => rfl
  | cons d l => cases d <;> dsimp only [sv] at h ⊢ <;> first | exact h | cases h

theorem s3m_lst (X : List dg) (h : s3m X = true) : lst false X = false := by
  induction X with
  | nil => rfl
  | cons d X ih =>
    cases d <;> try (dsimp [s3m, lst, is3] at h ⊢; exact ih h)
    cases X with
    | nil => contradiction
    | cons e X =>
      cases e <;> try contradiction
      dsimp [s3m, lst, is3] at h ⊢
      exact ih h

theorem s3m_sv (X : List dg) (h : s3m X = true) : sv false X = true := by
  induction X with
  | nil => rfl
  | cons d X ih =>
    cases d <;> try (dsimp [s3m, sv, is3] at h ⊢; exact ih h)
    cases X with
    | nil => contradiction
    | cons e X =>
      cases e <;> try contradiction
      dsimp [s3m, sv, is3] at h ⊢
      exact ih h

theorem s3m_snoc (X : List dg) (d : dg) (h : s3m X = true) (hd : d ≠ D3) : s3m (X ++ [d]) =
    true := by
  induction X with
  | nil => cases d <;> first | rfl | contradiction
  | cons x X ih =>
    cases x <;> try (dsimp [s3m] at h ⊢; exact ih h)
    cases X with
    | nil => contradiction
    | cons e X =>
      cases e <;> try contradiction
      dsimp [s3m] at h ⊢
      exact ih h

theorem s3m_snoc3 (X : List dg) (h : s3m X = true) : s3m (X ++ [D3, Dm]) = true := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    cases x <;> try (dsimp [s3m] at h ⊢; exact ih h)
    cases X with
    | nil => contradiction
    | cons e X =>
      cases e <;> try contradiction
      dsimp [s3m] at h ⊢
      exact ih h

theorem s3m_unsnoc (X : List dg) (d : dg) (hd : d ≠ Dm) (h : s3m (X ++ [d]) = true) : s3m X =
    true := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    cases x <;> try (dsimp [s3m] at h ⊢; exact ih h)
    cases X with
    | nil => cases d <;> contradiction
    | cons e X =>
      cases e <;> try (dsimp [s3m] at h; contradiction)
      dsimp [s3m] at h ⊢
      exact ih h

theorem rp_s3m {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (hRP : RP tp rout ds tx tp' rout') (h : s3m rout.reverse = true) : s3m rout'.reverse = true :=
      by
  induction hRP with
  | RP_nil tp rout => exact h
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    apply ih
    rw [List.reverse_cons]
    exact s3m_snoc rout.reverse d h hd
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    apply ih
    rw [rev_two]
    rw [List.reverse_cons] at h
    have h0 : s3m rout.reverse = true := by
      apply s3m_unsnoc rout.reverse dh _ h
      rcases hdh with rfl | rfl <;> decide
    rcases hdh with rfl | rfl
    · dsimp [sc]
      have h_assoc : rout.reverse ++ [D1, Dm] = (rout.reverse ++ [D1]) ++ [Dm] := by simp
      rw [h_assoc]
      exact s3m_snoc _ Dm (s3m_snoc _ D1 h0 (by decide)) (by decide)
    · dsimp [sc]
      exact s3m_snoc3 rout.reverse h0
  | RP_top ds _ _ _ _ ih => exact ih rfl
  | RP_detach ds _ _ _ _ ih => exact ih rfl
  | RP_trig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 rfl)

theorem iinc_sv {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF}
    (hI : IInc tp ws d0 ws' d0' g) (h : sv false (ws ++ [d0]) = true) : sv false (ws' ++ [d0']) =
      true := by
  rcases hI with ⟨ws, d0, hd0⟩ | ⟨t, ts, tx, rout, hr⟩ | ⟨t, ts, tx, d1, rest, hd1, hr⟩ |
    ⟨t, ts, tx, d1, e, rest, tx2, rout2, hde, hr, hr2⟩
  · rw [sv_app] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    cases h_lst : lst false ws <;> rcases hd0 with rfl | rfl <;> simp [h_lst, sv, sc] at h2 ⊢
  · exact s3m_sv _ (s3m_snoc _ D2 (rp_s3m hr rfl) (by decide))
  · have S := rp_s3m hr rfl
    rw [List.reverse_cons] at S
    have hd : d1 ≠ Dm := by rcases hd1 with rfl | rfl <;> decide
    have S0 : s3m rest.reverse = true := s3m_unsnoc rest.reverse d1 hd S
    rw [List.append_assoc, sv_app, s3m_sv rest.reverse S0, s3m_lst rest.reverse S0]
    rcases hd1 with rfl | rfl <;> rfl
  · exact s3m_sv _ (s3m_snoc _ D0 (rp_s3m hr2 rfl) (by decide))

theorem sv_3free (l : List dg) (h : count3 l = 0) : sv false l = true := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d <;> simp only [count3, sv, is3] at h ⊢ <;> first | exact ih h | omega

theorem wv_cons (d : dg) (l : List dg) : wv (d :: l) = dv d * (4 : ℤ) ^ l.length + wv l := rfl

theorem wv_le3 (w : List dg) : wv w ≤ (4 : ℤ) ^ w.length - 1 := by
  induction w with
  | nil => simp [wv]
  | cons d w ih =>
    have := pow4_ge1 w.length
    simp only [wv, List.length_cons, pow_succ]
    cases d <;> dsimp [dv] <;> omega

theorem max_unique (a : ℕ) : ∀ H : List dg, H.length = a → wv H = wv (List.replicate a D2) →
    H = List.replicate a D2 := by
  induction a with
  | zero =>
    intro H hl _
    cases H with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ a ih =>
    intro H hl hv
    cases H with
    | nil => simp at hl
    | cons d H =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.replicate_succ, wv, List.length_replicate, hl] at hv
      have L := wv_lower H
      have U := wv_le3 H
      have A := all2_wv a
      have P := pow4_ge1 a
      rw [hl] at L U
      have hd : d = D2 := by
        cases d <;> dsimp [dv] at hv <;> first | rfl | omega
      subst hd
      simp only [List.replicate_succ, List.cons.injEq, true_and]
      exact ih H hl (by dsimp [dv] at hv; omega)

theorem sv_top3 (x y : dg) (L : List dg) (h : sv false (x :: y :: L) = true) (hx : x = D3) :
    y = Dm ∨ y = D0 ∨ y = D1 := by
  subst hx
  cases y <;> simp [sv, is3] at h ⊢

theorem wv_m2 (n : ℕ) : 3 * wv (Dm :: List.replicate n D2) = -(4 : ℤ) ^ n - 2 := by
  simp only [wv, List.length_replicate, dv]
  have := all2_wv n
  omega

theorem low_sv_bound (x y : dg) (L : List dg) (hs : sv false (x :: y :: L) = true) :
    wv (x :: y :: L) ≤ 14 * (4 : ℤ) ^ L.length - 1 := by
  simp only [wv, List.length_cons, pow_succ]
  have U := wv_le3 L
  have P := pow4_ge1 L.length
  cases x with
  | Dm | D0 | D1 | D2 =>
    cases y <;> dsimp [dv] <;> omega
  | D3 =>
    rcases sv_top3 D3 y L hs rfl with rfl | rfl | rfl <;> dsimp [dv] <;> omega

theorem mul_small (q k x : ℤ) (hk : 0 < k) (hE : q * k = x) (hLU : -k < x ∧ x < k) : q = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : q * k ≤ (-1) * k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have : 1 * k ≤ q * k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem split_at {α : Type*} (w : List α) (a : ℕ) (ha : a ≤ w.length) :
    ∃ H L, w = H ++ L ∧ H.length = a := by
  refine ⟨w.take a, w.drop a, (List.take_append_drop a w).symm, ?_⟩
  simp [ha]

theorem unique_m2 (a J : ℕ) (w : List dg) (hs : sv false w = true)
    (hl : w.length = a + (J + 2))
    (hv : wv w = wv (List.replicate a D2 ++ Dm :: List.replicate (J + 1) D2)) :
    w = List.replicate a D2 ++ Dm :: List.replicate (J + 1) D2 := by
  obtain ⟨H, L, rfl, lH⟩ := split_at w a (by omega)
  rw [List.length_append, lH] at hl
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩
  · simp at hl
  · simp at hl
  · have lL : L.length = J := by simp at hl; omega
    have S3 : sv false (x :: y :: L) = true := by
      rw [sv_app] at hs
      simp only [Bool.and_eq_true] at hs
      have hs2 := hs.2
      cases h_lst : lst false H with
      | false => rw [h_lst] at hs2; exact hs2
      | true => rw [h_lst] at hs2; exact sv_mono _ hs2
    have B := low_sv_bound x y L S3
    rw [lL] at B
    have Lo := wv_lower (x :: y :: L)
    simp only [List.length_cons, lL, pow_succ] at Lo
    rw [wv_app H, wv_app (List.replicate a D2)] at hv
    simp only [List.length_cons, List.length_replicate, lL, pow_succ] at hv
    have M := wv_m2 (J + 1)
    rw [pow_succ] at M
    have P := pow4_ge1 J
    have EH : wv H = wv (List.replicate a D2) := by
      have hE : (wv H - wv (List.replicate a D2)) * (16 * (4 : ℤ) ^ J) =
          wv (Dm :: List.replicate (J + 1) D2) - wv (x :: y :: L) := by
        calc (wv H - wv (List.replicate a D2)) * (16 * (4 : ℤ) ^ J)
          _ = wv H * ((4 : ℤ) ^ J * 4 * 4) - wv (List.replicate a D2) * ((4 : ℤ) ^ J * 4 * 4) := by
            ring
          _ = wv (Dm :: List.replicate (J + 1) D2) - wv (x :: y :: L) := by omega
      have hQ : wv H - wv (List.replicate a D2) = 0 :=
        mul_small (wv H - wv (List.replicate a D2)) (16 * (4 : ℤ) ^ J)
          (wv (Dm :: List.replicate (J + 1) D2) - wv (x :: y :: L))
          (by omega) hE ⟨by omega, by omega⟩
      omega
    have EL : wv (x :: y :: L) = wv (Dm :: List.replicate (J + 1) D2) := by
      rw [EH] at hv
      omega
    rw [max_unique a H lH EH]
    congr 1
    rw [wv_cons] at EL
    simp only [List.length_cons, lL, pow_succ] at EL
    have Lo2 := wv_lower (y :: L)
    simp only [List.length_cons, lL, pow_succ] at Lo2
    have hx : x = Dm := by
      cases x <;> dsimp [dv] at EL <;> first | rfl | omega
    subst hx
    congr 1
    apply max_unique (J + 1) (y :: L) (by simp [lL])
    rw [wv_cons Dm (List.replicate (J + 1) D2)] at EL
    simp only [List.length_replicate, pow_succ, dv] at EL
    omega

def ctxD (b i : ℕ) : List dg := if i ≤ b then U (b - i) i else List.replicate b Dm
def ctD (b i : ℕ) : zF := if i = b then EXT else []

theorem ctxD_ok (b i : ℕ) : RP TLone [] (ctxD b i) (ctD b i) TLone (ctxD b (i + 1)).reverse := by
  unfold ctxD ctD
  by_cases h1 : i ≤ b
  · by_cases h2 : i + 1 ≤ b
    · have hne : i ≠ b := by omega
      simp only [h1, h2, hne, ↓reduceIte]
      have hsub : b - i = (b - (i + 1)) + 1 := by omega
      rw [hsub]
      exact rp_wave TLone (b - (i + 1)) i
    · have heq : i = b := by omega
      subst heq
      simp only [le_refl, h2, ↓reduceIte, Nat.sub_self]
      rw [← List.nil_append EXT]
      apply RP.RP_detach
      simpa using rp_copy TLone (List.replicate i Dm) (count3_repeatm i) []
  · have h2 : ¬(i + 1 ≤ b) := by omega
    have hne : i ≠ b := by omega
    simp only [h1, h2, hne, ↓reduceIte]
    simpa using rp_copy TLone (List.replicate b Dm) (count3_repeatm b) []

theorem TR_D1 (b s : ℕ) : ∀ i : ℕ, b < i → TR (ctD b) i s = ([1] : zF) ^ (3 * s) := by
  induction s with
  | zero => intro i _; rfl
  | succ s ih =>
    intro i hi
    simp only [TR, ih (i + 1) (by omega), ctD]
    have hne : i ≠ b := by omega
    simp only [hne, ↓reduceIte, List.append_nil]
    rw [show 3 * (s + 1) = 3 * s + 3 by omega, lpow_add]
    rfl

theorem TR_D (b s : ℕ) :
    ∀ i : ℕ, i ≤ b → b < i + s →
      TR (ctD b) i s =
        (([1] : zF) ^ (3 * (i + s - (b + 1)))) ++ EXT ++ (([1] : zF) ^ (3 * (b + 1 - i))) := by
  induction s with
  | zero => intro i hi hs; omega
  | succ s ih =>
    intro i hi hs
    simp only [TR]
    by_cases heq : i = b
    · subst heq
      rw [TR_D1 i s (i + 1) (by omega)]
      unfold ctD
      simp only [↓reduceIte]
      have h1 : i + (s + 1) - (i + 1) = s := by omega
      have h2 : i + 1 - i = 1 := by omega
      rw [h1, h2]
      rfl
    · rw [ih (i + 1) (by omega) (by omega)]
      unfold ctD
      simp only [heq, ↓reduceIte, List.append_nil]
      have h1 : i + 1 + s - (b + 1) = i + (s + 1) - (b + 1) := by omega
      have h2 : 3 * (b + 1 - i) = 3 * (b + 1 - (i + 1)) + 3 := by omega
      rw [h1, h2, lpow_add]
      simp [List.append_assoc]

theorem par_step {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF} {k : ℕ}
    (hI : IInc tp ws d0 ws' d0' g)
    (hf : d0 = D0 ∨ d0 = D2 → k = 0)
    (hs : d0 = D1 ∨ d0 = D3 → 1 ≤ k)
    (hd : d0 ≠ Dm) :
    (par d0 = false ∧ k = 0 ∧ par d0' = true) ∨ (par d0 = true ∧ 1 ≤ k ∧ par d0' = false) := by
  have hp := iinc_par hI
  rw [hp]
  cases d0 with
  | Dm => contradiction
  | D0 => exact Or.inl ⟨rfl, hf (Or.inl rfl), rfl⟩
  | D1 => exact Or.inr ⟨rfl, hs (Or.inl rfl), rfl⟩
  | D2 => exact Or.inl ⟨rfl, hf (Or.inr rfl), rfl⟩
  | D3 => exact Or.inr ⟨rfl, hs (Or.inr rfl), rfl⟩

def ta : dg → ℕ
  | Dm => 2 | D0 => 2 | D1 => 3 | D2 => 3 | D3 => 4

def tb : dg → ℕ
  | Dm => 3 | D0 => 2 | D1 => 3 | D2 => 2 | D3 => 3

def toks : List dg → List ℕ
  | [] => []
  | d :: ds => ta d :: tb d :: toks ds

def tok (l : side) (t : ℕ) : side := l <~ [0] <~ (([1] : zF) ^ t)

def tokside (ts : List ℕ) (l : side) : side := ts.foldl tok l

theorem Rl_tok (d : dg) (l : side) : l <~ Rl d = tok (tok l (ta d)) (tb d) := by
  cases d <;> rfl

theorem toks_app (X Y : List dg) : toks (X ++ Y) = toks X ++ toks Y := by
  induction X with
  | nil => rfl
  | cons d X ih => simp [toks, ih]

theorem lstack_tok (ds : List dg) (l : side) : lstack ds l = tokside (toks ds.reverse) l := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [lstack, List.reverse_cons, ih, Rl_tok, toks_app, tokside, List.foldl_append]
    rfl

theorem lone_reading (ws W : List dg) (l0 : side) (h : toks W = 2 :: (toks ws ++ [3])) :
    lstack (D2 :: ws.reverse) (base (TDig D2) l0) = lstack W.reverse (base TLone l0) <~ [1, 1, 0] :=
      by
  rw [lstack_tok, lstack_tok]
  simp only [List.reverse_cons, List.reverse_reverse]
  change tokside (toks (ws ++ [D2])) (tokside [3, 2] (l0 <~ [0])) =
    tokside [2] (tokside (toks W) (tokside [3] (l0 <~ [0])))
  unfold tokside
  rw [← List.foldl_append, ← List.foldl_append, ← List.foldl_append]
  congr 1
  rw [toks_app, h]
  simp [toks, ta, tb, List.append_assoc]

theorem toks_rep2 (n : ℕ) : 2 :: toks (List.replicate n D2) = toks (List.replicate n Dm) ++ [2] :=
    by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, toks, ta, tb, ih]

theorem toks_rep3 (n : ℕ) : 3 :: toks (List.replicate n Dm) = toks (List.replicate n D2) ++ [3] :=
    by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, toks, ta, tb, ← ih]

theorem lr_even (A j : ℕ) :
    toks (List.replicate A Dm ++ [D0, D1] ++ List.replicate j Dm) =
      2 :: (toks (List.replicate A D2 ++ [Dm] ++ List.replicate j D2) ++ [3]) := by
  rw [toks_app, toks_app, toks_app, toks_app]
  dsimp [toks, ta, tb]
  have h1 := toks_rep2 A
  have h2 := toks_rep3 j
  calc toks (List.replicate A Dm) ++ [2, 2, 3, 3] ++ toks (List.replicate j Dm)
    _ = (toks (List.replicate A Dm) ++ [2]) ++ [2, 3] ++ (3 :: toks (List.replicate j Dm)) := by
      simp [List.append_assoc]
    _ = (2 :: toks (List.replicate A D2)) ++ [2, 3] ++ (toks (List.replicate j D2) ++ [3]) := by
      rw [← h1, h2]
    _ = 2 :: ((toks (List.replicate A D2) ++ [2, 3] ++ toks (List.replicate j D2)) ++ [3]) := by
      simp [List.append_assoc]

theorem rp_waveR (tp : top) (rout : List dg) (a c : ℕ) :
    RP tp rout (U (a + 1) c) [] tp ((U a (c + 1)).reverse ++ rout) := by
  unfold U
  rw [List.append_assoc]
  apply rp_pre tp (List.replicate (a + 1) D2) (count3_repeat2 (a + 1))
  rw [List.reverse_replicate]
  simp only [List.replicate_succ, List.cons_append, List.nil_append]
  apply RP.RP_fire tp (List.replicate a D2 ++
    rout) D2 (List.replicate c Dm) [] tp ((U a (c + 1)).reverse ++ rout) (Or.inr rfl)
  dsimp [sc]
  have hc :=
    rp_copy tp (List.replicate c Dm) (count3_repeatm c) (Dm :: D3 :: (List.replicate a D2 ++ rout))
  rw [List.reverse_replicate] at hc
  have heq : (U a (c + 1)).reverse ++ rout =
    List.replicate c Dm ++ Dm :: D3 :: (List.replicate a D2 ++ rout) := by
    rw [rev_U, repeat_snoc]
    simp [List.replicate_succ, List.append_assoc]
  rw [heq]
  exact hc

theorem rp_copy0 (tp : top) (Q : List dg) (h : count3 Q = 0) : RP tp [] Q [] tp Q.reverse := by
  simpa using rp_copy tp Q h []

def tgt (x : dg) : Prop := x = Dm ∨ x = D0 ∨ x = D1

def nt : dg → ℕ
  | Dm | D1 => 3
  | _ => 0

def ctxF (Q0 : List dg) (x : dg) (b i : ℕ) : List dg :=
  if i ≤ b then Q0 ++ [x] ++ U (b - i) i else Q0 ++ [sc x] ++ List.replicate (b + 1) Dm

def ctF (x : dg) (b i : ℕ) : zF :=
  if i = b then ([1] : zF) ^ (nt x) else []

theorem sc_ne3 (x : dg) (h : tgt x) : sc x ≠ D3 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem tgt_ne3 (x : dg) (h : tgt x) : x ≠ D3 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem count3_one (d : dg) (h : d ≠ D3) : count3 [d] = 0 := by
  cases d <;> first | rfl | contradiction

theorem repeat_app1 {α : Type*} (x : α) (n : ℕ) : List.replicate n x ++ [x] =
    List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem fire_tgt (tp : top) (Q0 : List dg) (x : dg) (c : ℕ)
    (htp : topok tp) (hQ : count3 Q0 = 0) (hx : tgt x) :
    RP tp [] (Q0 ++ [x] ++ [D3] ++ List.replicate c Dm) (([1] : zF) ^ (nt x)) tp
      (Q0 ++ [sc x] ++ List.replicate (c + 1) Dm).reverse := by
  simp only [List.append_assoc]
  apply rp_pre tp Q0 hQ
  rw [List.append_nil]
  simp only [List.cons_append, List.nil_append]
  apply RP.RP_can tp Q0.reverse x (D3 :: List.replicate c Dm) (([1] : zF) ^ (nt x)) tp
    (Q0 ++ (sc x :: List.replicate (c + 1) Dm)).reverse (tgt_ne3 x hx)
  have hcp : ∀ rout : List dg,
    RP tp rout (List.replicate (c + 1) Dm) [] tp ((List.replicate (c + 1) Dm).reverse ++ rout) :=
    fun rout => rp_copy tp (List.replicate (c + 1) Dm) (count3_repeatm (c + 1)) rout
  have sweepQ : ∀ e : dg, e ≠ D3 → RP tp [] (e :: Q0.reverse).reverse [] tp (e :: Q0.reverse) := by
    intro e he
    have hrev1 : (e :: Q0.reverse).reverse = Q0 ++ [e] := by simp
    have hrev2 : e :: Q0.reverse = (Q0 ++ [e]).reverse ++ [] := by simp
    rw [hrev1, hrev2]
    apply rp_copy
    rw [count3_app, hQ, count3_one e he]
  have hrev_out : (Q0 ++ (sc x :: List.replicate (c + 1) Dm)).reverse =
      (List.replicate (c + 1) Dm).reverse ++ (sc x :: Q0.reverse) := by
    simp [List.reverse_append, List.append_assoc]
  rw [hrev_out]
  rcases hx with rfl | rfl | rfl
  · dsimp [nt, sc]
    exact RP.RP_trig tp Q0.reverse Dm D0 (List.replicate c Dm) [] tp (D0 :: Q0.reverse) [] tp _
      htp (Or.inl ⟨rfl, rfl⟩) (sweepQ D0 (by decide)) (hcp (D0 :: Q0.reverse))
  · dsimp [nt, sc]
    apply RP.RP_fire tp Q0.reverse D0 (List.replicate c Dm) [] tp _ (Or.inl rfl)
    dsimp [sc]
    have h := rp_copy tp (List.replicate c Dm) (count3_repeatm c) (Dm :: D1 :: Q0.reverse)
    rw [List.reverse_replicate] at h ⊢
    rw [← repeat_app1 Dm c, List.append_assoc]
    exact h
  · dsimp [nt, sc]
    exact RP.RP_trig tp Q0.reverse D1 D2 (List.replicate c Dm) [] tp (D2 :: Q0.reverse) [] tp _
      htp (Or.inr ⟨rfl, rfl⟩) (sweepQ D2 (by decide)) (hcp (D2 :: Q0.reverse))

theorem ctxF_ok (tp : top) (Q0 : List dg) (x : dg) (b i : ℕ)
    (htp : topok tp) (hQ : count3 Q0 = 0) (hx : tgt x) :
    RP tp [] (ctxF Q0 x b i) (ctF x b i) tp (ctxF Q0 x b (i + 1)).reverse := by
  unfold ctxF ctF
  have hQx : count3 (Q0 ++ [x]) = 0 := by
    rw [count3_app, hQ, count3_one x (tgt_ne3 x hx)]
  by_cases h1 : i ≤ b
  · by_cases h2 : i + 1 ≤ b
    · have hne : i ≠ b := by omega
      simp only [h1, h2, hne, ↓reduceIte]
      apply rp_pre tp (Q0 ++ [x]) hQx
      rw [List.append_nil]
      have hsub : b - i = (b - (i + 1)) + 1 := by omega
      rw [hsub]
      have hrev : (Q0 ++ [x] ++ U (b - (i + 1)) (i + 1)).reverse =
          (U (b - (i + 1)) (i + 1)).reverse ++ (Q0 ++ [x]).reverse := by
        rw [List.reverse_append]
      rw [hrev]
      exact rp_waveR tp (Q0 ++ [x]).reverse (b - (i + 1)) i
    · have heq : i = b := by omega
      subst heq
      simp only [le_refl, h2, ↓reduceIte, Nat.sub_self]
      unfold U
      simpa [List.append_assoc] using fire_tgt tp Q0 x i htp hQ hx
  · have h2 : ¬(i + 1 ≤ b) := by omega
    have hne : i ≠ b := by omega
    simp only [h1, h2, hne, ↓reduceIte]
    rw [← List.append_nil (Q0 ++ [sc x] ++ List.replicate (b + 1) Dm).reverse]
    apply rp_copy
    rw [count3_app, count3_app, hQ, count3_one (sc x) (sc_ne3 x hx), count3_repeatm]

theorem TR_F1 (x : dg) (b s : ℕ) : ∀ i : ℕ, b < i → TR (ctF x b) i s = ([1] : zF) ^ (3 * s) := by
  induction s with
  | zero => intro i _; rfl
  | succ s ih =>
    intro i hi
    simp only [TR, ih (i + 1) (by omega), ctF]
    have hne : i ≠ b := by omega
    simp only [hne, ↓reduceIte, List.append_nil]
    rw [show 3 * (s + 1) = 3 * s + 3 by omega, lpow_add]
    rfl

theorem TR_F (x : dg) (b s : ℕ) :
    ∀ i : ℕ, i ≤ b → b < i + s → TR (ctF x b) i s = ([1] : zF) ^ (3 * s + nt x) := by
  induction s with
  | zero => intro i hi hs; omega
  | succ s ih =>
    intro i hi hs
    simp only [TR]
    by_cases heq : i = b
    · subst heq
      rw [TR_F1 x i s (i + 1) (by omega)]
      unfold ctF
      simp only [↓reduceIte]
      change (([1] : zF) ^ (3 * s)) ++ (([1] : zF) ^ nt x) ++ (([1] : zF) ^ 3) = _
      rw [← lpow_add, ← lpow_add]
      congr 1; omega
    · rw [ih (i + 1) (by omega) (by omega)]
      unfold ctF
      simp only [heq, ↓reduceIte, List.append_nil]
      change (([1] : zF) ^ (3 * s + nt x)) ++ (([1] : zF) ^ 3) = _
      rw [← lpow_add]
      congr 1; omega

theorem TR_F0 (x : dg) (b s : ℕ) :
    ∀ i : ℕ, i + s ≤ b → TR (ctF x b) i s = ([1] : zF) ^ (3 * s) := by
  induction s with
  | zero => intro i _; rfl
  | succ s ih =>
    intro i hi
    simp only [TR, ih (i + 1) (by omega), ctF]
    have hne : i ≠ b := by omega
    simp only [hne, ↓reduceIte, List.append_nil]
    change (([1] : zF) ^ (3 * s)) ++ (([1] : zF) ^ 3) = _
    rw [← lpow_add]
    rfl

theorem TR_nil (s : ℕ) : ∀ i : ℕ, TR (fun _ => []) i s = ([1] : zF) ^ (3 * s) := by
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro i
    simp only [TR, ih (i + 1), List.append_nil]
    change (([1] : zF) ^ (3 * s)) ++ (([1] : zF) ^ 3) = _
    rw [← lpow_add]
    rfl

theorem mlone_tok (X : side) :
    X <~ MLONE = tokside [3, 2, 3, 4, 3, 2, 3, 4, 3, 2, 2, 2, 2] X <~ [1, 0] := rfl

theorem lone_merge (REP W1 : List dg) (l0 : side) (h : toks (D2 :: REP) = 3 :: (toks W1 ++ [2])) :
    lstack (D0 :: (W1 ++ [Dm, Dm, D3, Dm, D3, D0]).reverse) (base TLone l0) <~ [1, 0] =
      lstack REP.reverse (base (TDig D2) l0) <~ MLONE := by
  rw [mlone_tok, lstack_tok, lstack_tok]
  simp only [List.reverse_cons, List.reverse_reverse]
  change tokside (toks ((W1 ++ [Dm, Dm, D3, Dm, D3, D0]) ++ [D0])) (tokside [3] (l0 <~ [0])) <~
    [1, 0] =
    tokside [3, 2, 3, 4, 3, 2, 3, 4, 3, 2, 2, 2,
      2] (tokside (toks REP) (tokside [3, 2] (l0 <~ [0]))) <~ [1, 0]
  unfold tokside
  rw [← List.foldl_append, ← List.foldl_append, ← List.foldl_append]
  congr 2
  change [3] ++ toks ((W1 ++ [Dm, Dm, D3, Dm, D3, D0]) ++ [D0]) =
    toks (D2 :: REP) ++ [3, 2, 3, 4, 3, 2, 3, 4, 3, 2, 2, 2, 2]
  rw [h, toks_app, toks_app]
  simp [toks, ta, tb, List.append_assoc]

theorem rec_out (REP : List dg) (L : side) (T : List dg) (d0 : dg) (M : zF)
    (h : ∀ Y : side, Y <~ M = lstack (d0 :: T.reverse) (Y <~ [1]) <~ [1, 0]) :
    decstack REP (L <~ TB (TDig D2)) <~ M =
      lstack (d0 :: (REP ++ T).reverse) (base (TDig D2) L) <~ [1, 0] := by
  rw [h, dec_l, TB_base (TDig D2) L (Or.inr (Or.inl rfl)), List.reverse_append]
  change lstack (d0 :: T.reverse) (lstack REP.reverse (base (TDig D2) L)) <~ [1, 0] =
    lstack ((d0 :: T.reverse) ++ REP.reverse) (base (TDig D2) L) <~ [1, 0]
  rw [lstack_app]

theorem absorb_inv (L : List dg) (d : dg) (h : Inv L d) : Inv (L ++ [d]) D0 := by
  unfold Inv at h ⊢
  obtain ⟨s, hE, h0⟩ := ok_app_l false L [lowc d] h
  rw [List.append_assoc]
  apply ok_app_r false L s [d, lowc D0] hE
  unfold ok at h0 ⊢
  cases d <;> cases s <;> dsimp [lowc, scan] at h0 ⊢ <;> first | decide | contradiction

theorem lv_ge1 (w : List dg) : (1 : ℤ) ≤ lv w := by
  unfold lv
  have := wv_lower w
  omega

theorem lv_cons (x : dg) (W : List dg) :
    lv (x :: W) = 3 * dv x * (4 : ℤ) ^ W.length + lv W + 3 * (4 : ℤ) ^ W.length := by
  unfold lv
  simp only [wv, List.length_cons, pow_succ]
  ring

theorem lv_snoc_len (W : List dg) (d : dg) :
    lv (W ++ [d]) = 3 * wv (W ++ [d]) + (4 : ℤ) ^ (W.length + 1) := by
  unfold lv
  simp

theorem ok_true_large (X : List dg) (ht : ok true X) (hf : ¬ok false X) :
    2 * (4 : ℤ) ^ X.length - 1 ≤ 3 * wv X := by
  induction X with
  | nil =>
    exfalso; apply hf; unfold ok; simp [scan]
  | cons d X ih =>
    simp only [List.length_cons, wv, pow_succ]
    have hp := pow4_ge1 X.length
    unfold ok at ht hf
    cases d <;> dsimp [scan, dv] at ht hf ⊢
    · exact False.elim (hf ht)
    · exact False.elim (hf ht)
    · exact False.elim (hf ht)
    · have := ih ht hf; omega
    · have := wv_lower X; omega

theorem force_m (L : List dg) (d : dg) (hI : Inv L d) (hn : L ≠ [])
    (hv : lv (L ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ L.length) :
    ∃ B, L = Dm :: B ∧ Inv B d := by
  cases L with
  | nil => contradiction
  | cons x B =>
    simp only [List.cons_append, List.length_cons] at hv
    rw [lv_cons, List.length_append, List.length_singleton] at hv
    have H1 := lv_ge1 (B ++ [d])
    have H4 := pow4_ge1 (B.length + 1)
    have hx : x = Dm := by
      cases x <;> dsimp [dv] at hv <;> first | rfl | omega
    subst hx
    refine ⟨B, rfl, ?_⟩
    dsimp [dv] at hv
    unfold Inv ok at hI ⊢
    simp only [List.cons_append, scan] at hI
    cases hE : scan false (B ++ [lowc d]) with
    | some _ => simp
    | none =>
      exfalso
      have hf : ¬ok false (B ++ [lowc d]) := by unfold ok; simp [hE]
      have hL := ok_true_large (B ++ [lowc d]) hI hf
      rw [List.length_append, List.length_singleton, wv_snoc] at hL
      rw [lv_snoc_len, wv_snoc] at hv
      have hlow : dv (lowc d) ≤ dv d + 1 := by cases d <;> decide
      omega

theorem pow4_mod3 (n : ℕ) : ∃ q : ℤ, (4 : ℤ) ^ n = 3 * q + 1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨4 * q + 1, ?_⟩
    rw [pow_succ, hq]
    ring

theorem cls_U (a c : ℕ) : cls (U a c) = 7 * a + 9 + 7 * c := by
  unfold U
  simp only [cls_app, cls_rep2, cls_dm, cls, cl]

theorem lz_len (n : ℕ) : (([0] : zF) ^ n).length = n := by
  simp [lpow_length]

theorem count_to_top (W : List dg) (d : dg)
    (h : 3 * wv (W ++ [d]) + 5 ≤ 2 * (4 : ℤ) ^ (W.length + 1)) :
    ∃ k1 : ℕ, 3 * (wv (W ++ [d]) + (k1 : ℤ)) = 2 * (4 : ℤ) ^ (W.length + 1) - 5 := by
  obtain ⟨q, hq⟩ := pow4_mod3 (W.length + 1)
  refine ⟨(2 * q - 1 - wv (W ++ [d])).toNat, ?_⟩
  omega

def zm : ℕ → List dg
  | 0 => []
  | r + 1 => [D0, Dm] ++ zm r

theorem zm_snoc (r : ℕ) : zm r ++ [D0, Dm] = zm (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [zm, ih]

theorem count3_zm (r : ℕ) : count3 (zm r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [zm, count3, ih]

theorem zm_length (r : ℕ) : (zm r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [zm, ih]; omega

def SG : ℕ → ℕ → zF
  | _, 0 => []
  | j, s + 1 => [1, 1, 1, 1, 1, 1] ++ (([0] : zF) ^ (2 * (4 ^ j - 1))) ++ SG (j - 1) s

theorem SG_S (j s : ℕ) (r : side) :
    SG j (s + 1) +> r =
      [1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ j - 1))) +> SG (j - 1) s +> r := by
  simp [SG]

theorem pow4_pos (j : ℕ) : 1 ≤ 4 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem pow4_nat (j : ℕ) : ((4 ^ j - 1 : ℕ) : ℤ) = (4 : ℤ) ^ j - 1 := by
  have h := pow4_pos j
  rw [Int.ofNat_sub h]
  push_cast
  rfl

theorem lv_2s3 (c : ℕ) : lv (List.replicate c D2 ++ [D3]) = 3 * (4 : ℤ) ^ (c + 1) + 1 := by
  unfold lv
  rw [List.length_append, List.length_replicate, List.length_singleton, wv_app]
  simp only [wv, List.length_nil, pow_zero, List.length_cons, pow_succ, dv]
  have := all2_wv c
  omega

theorem lv_2s1 (c : ℕ) : lv (List.replicate c D2 ++ [D1]) = 3 * (4 : ℤ) ^ (c + 1) - 5 := by
  unfold lv
  rw [List.length_append, List.length_replicate, List.length_singleton, wv_app]
  simp only [wv, List.length_nil, pow_zero, List.length_cons, pow_succ, dv]
  have := all2_wv c
  omega

theorem lv_X2s3 (X : List dg) (c : ℕ) :
    lv (X ++ List.replicate c D2 ++ [D3]) = (lv X + 2) * (4 : ℤ) ^ (c + 1) + 1 := by
  rw [List.append_assoc, lv_app, lv_2s3, List.length_append, List.length_replicate,
    List.length_singleton]
  ring

theorem lv_zero (X : List dg) : lv (X ++ [D0]) = 4 * lv X := by
  rw [lv_snoc]; dsimp [dv]; ring

theorem pow4_S (a : ℕ) : (4 : ℤ) ^ (a + 1) = 4 * (4 : ℤ) ^ a := by
  rw [pow_succ]; ring

def gw (L : List dg) (r : ℕ) : List dg := L ++ List.replicate (r - 2) D2 ++ [D3]

theorem gw_step (L : List dg) (r : ℕ) (hr : 2 ≤ r) : lv (gw L (r + 1)) = 4 * lv (gw L r) - 3 := by
  unfold gw
  have hsub : r + 1 - 2 = (r - 2) + 1 := by omega
  rw [hsub, lv_X2s3, lv_X2s3, pow4_S ((r - 2) + 1)]
  ring

theorem gw_ok (L : List dg) (r : ℕ) (h : scan false L = some true) : ok false (gw L r) := by
  unfold gw ok
  rw [List.append_assoc, scan_app, h]
  induction (r - 2) with
  | zero => simp [scan]
  | succ n ih => simpa [List.replicate_succ, scan] using ih

theorem gw_length (L : List dg) (r : ℕ) (hr : 2 ≤ r) : (gw L r).length = L.length + r - 1 := by
  unfold gw
  simp; omega

theorem SG_len (j s : ℕ) : (SG j (s + 1)).length = 6 + 2 * (4 ^ j - 1) + (SG (j - 1) s).length := by
  simp [SG, lz_len]; omega

theorem cls_zm (r : ℕ) : cls (zm r) = 13 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [zm, cls, cl, ih]; omega

theorem count3_pos012 (A : List dg) (h : ∀ x ∈ A, pos012 x) : count3 A = 0 := by
  induction A with
  | nil => rfl
  | cons d A ih =>
    rcases h d List.mem_cons_self with rfl | rfl | rfl <;>
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem lv_mod3 (w : List dg) : ∃ q : ℤ, lv w = 3 * q + 1 := by
  obtain ⟨q, hq⟩ := pow4_mod3 w.length
  refine ⟨wv w + q, ?_⟩
  unfold lv; omega

theorem pa_conv (B : List dg) (d : dg) (hI : Inv B d)
    (hv : 4 * lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ (B.length + 1)) :
    ∃ B1, B ++ [d] = Dm :: B1 ∧ Inv B1 D0 ∧ B1.length = B.length ∧
      lv (B1 ++ [D0]) = 4 * lv (B ++ [d]) := by
  obtain ⟨B1, hE, hI1⟩ :=
    force_m (B ++ [d]) D0 (absorb_inv B d hI) (by simp) (by rw [lv_zero]; simpa using hv)
  refine ⟨B1, hE, hI1, ?_, ?_⟩
  · have := congrArg List.length hE; simp at this; omega
  · rw [← lv_zero (B ++ [d]), hE]; exact (lv_dm 1 (B1 ++ [D0])).symm

theorem SG_split (j s1 s2 : ℕ) (r : side) : SG j (s1 + s2) +> r = SG j s1 +> SG (j - s1) s2 +> r :=
    by
  induction s1 generalizing j with
  | zero => simp [SG]
  | succ s1 ih =>
    rw [Nat.succ_add, SG_S, SG_S, ih]
    have hsub : j - 1 - s1 = j - (s1 + 1) := by omega
    rw [hsub]

theorem SG_app (j s1 s2 : ℕ) : SG j (s1 + s2) = SG j s1 ++ SG (j - s1) s2 := by
  induction s1 generalizing j with
  | zero => simp [SG]
  | succ s1 ih =>
    rw [Nat.succ_add, SG, SG, ih]
    have hsub : j - 1 - s1 = j - (s1 + 1) := by omega
    rw [hsub]
    simp [List.append_assoc]

theorem SG_split_len (j s1 s2 : ℕ) : (SG j (s1 + s2)).length =
    (SG j s1).length + (SG (j - s1) s2).length := by
  rw [SG_app, List.length_append]

theorem SG11 : (SG 1 1).length = 12 := rfl

def dgt (a b : ℕ) : dg :=
  if a == 2 && b == 2 then D0
  else if a == 2 && b == 3 then Dm
  else if a == 3 && b == 2 then D2
  else D1

def repair : ℕ → List dg → List dg
  | b, [] => [dgt b 2]
  | b, d :: W => dgt b (ta d) :: repair (tb d) W

def REPof : List dg → List dg
  | [] => []
  | d :: W => repair (tb d) W

theorem dgt_tok (a b : ℕ) (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) :
    ta (dgt a b) = a ∧ tb (dgt a b) = b ∧ dgt a b ≠ D3 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem ta_tb (d : dg) (hd : d ≠ D3) : (ta d = 2 ∨ ta d = 3) ∧ (tb d = 2 ∨ tb d = 3) := by
  cases d <;> first | decide | contradiction

theorem toks_repair (W : List dg) (h3 : count3 W = 0) :
    ∀ b : ℕ, b = 2 ∨ b = 3 → toks (repair b W) = b :: (toks W ++ [2]) ∧
      count3 (repair b W) = 0 := by
  induction W with
  | nil =>
    intro b hb
    obtain ⟨e1, e2, e3⟩ := dgt_tok b 2 hb (Or.inl rfl)
    simp only [repair, toks, e1, e2, List.nil_append, true_and]
    rw [count3_can _ _ e3]; rfl
  | cons d W ih =>
    intro b hb
    have hd : d ≠ D3 := by intro h; subst h; simp [count3] at h3
    have h3' : count3 W = 0 := by rw [count3_can d W hd] at h3; exact h3
    obtain ⟨ha, hb'⟩ := ta_tb d hd
    obtain ⟨e1, e2, e3⟩ := dgt_tok b (ta d) hb ha
    obtain ⟨ih1, ih2⟩ := ih h3' (tb d) hb'
    simp only [repair, toks, e1, e2, ih1, List.cons_append, true_and]
    rw [count3_can _ _ e3]
    exact ih2

theorem REP_ok (d : dg) (W : List dg) (h3 : count3 (d :: W) = 0) (ha : ta d = 2) :
    toks (D2 :: REPof (d :: W)) = 3 :: (toks (d :: W) ++ [2]) ∧
    REPof (d :: W) ≠ [] ∧
    count3 (REPof (d :: W)) = 0 := by
  have hd : d ≠ D3 := by intro h; subst h; simp [count3] at h3
  have h3' : count3 W = 0 := by rw [count3_can d W hd] at h3; exact h3
  obtain ⟨_, hb⟩ := ta_tb d hd
  obtain ⟨hE, hC⟩ := toks_repair W h3' (tb d) hb
  refine ⟨?_, by cases W <;> simp [repair, REPof], hC⟩
  simp only [REPof, toks, hE, ha, List.cons_append]
  rfl

theorem S3B_app (l1 l2 : List ℕ) : S3B (l1 ++ l2) = S3B l2 ++ S3B l1 := by
  induction l1 with
  | nil => simp [S3B]
  | cons k l1 ih => simp [S3B, ih, List.append_assoc]

theorem pow4_ge_lin (N : ℕ) : 4 * (N + 1) + 8 ≤ 4 ^ (N + 2) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by omega, Nat.pow_succ]
    omega

theorem S3B_SG (K : ℕ → ℕ → List ℕ)
    (K1 : ∀ x : ℕ, K 1 x = [x + 12])
    (KS : ∀ N x : ℕ, 1 ≤ N →
      K (N + 1) x = K N (2 * 4 ^ (N + 1) - 3 * (N + 1) - 8) ++ [x + 3 * (N + 1) + 9]) :
    ∀ (N x : ℕ) (T : side), 1 ≤ N →
      S3B (K N x) +> (([0] : zF) ^ 6) +> T = (([0] : zF) ^ (x + 3 * N + 9)) +> SG N N +> T := by
  intro N
  induction N with
  | zero => intro x T hN; omega
  | succ N ih =>
    intro x T _
    cases N with
    | zero =>
      rw [K1]
      have h12 : x + 3 * 1 + 9 = x + 12 := by omega
      rw [h12]
      simp [S3B, SG]
    | succ N =>
      rw [KS (N + 1) x (by omega), S3B_app]
      simp only [S3B, List.nil_append, Str_app_assoc]
      rw [ih (2 * 4 ^ (N + 2) - 3 * (N + 2) - 8) T (by omega)]
      rw [SG_S (N + 2) (N + 1)]
      have h_sub : (N + 2) - 1 = N + 1 := rfl
      rw [h_sub]
      have hlin := pow4_ge_lin N
      have hpow : 2 * 4 ^ (N + 2) - 3 * (N + 2) - 8 + 3 * (N + 1) + 9 = 2 * (4 ^ (N + 2) - 1) := by
        omega
      rw [hpow]

theorem count3_W (A : ℕ) (Y : List dg) (j : ℕ) (h : count3 Y = 0) :
    count3 (List.replicate A Dm ++ Y ++ List.replicate j Dm) = 0 := by
  simp [count3_app, count3_repeatm, h]

theorem scan_3free (s : Bool) (B : List dg) (h : count3 B = 0) : ∃ s', scan s B = some s' := by
  induction B generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons d B ih =>
    cases d <;> dsimp [count3, scan] at h ⊢ <;> first | exact ih _ h | omega

def tsum (l : List ℕ) : ℕ := l.foldr (· + ·) 0

theorem tsum_app (X Y : List ℕ) : tsum (X ++ Y) = tsum X + tsum Y := by
  induction X with
  | nil => simp [tsum]
  | cons a X ih => simp [tsum] at ih ⊢; omega

theorem cls_toks (W : List dg) : tsum (toks W) + 2 * W.length = cls W := by
  induction W with
  | nil => rfl
  | cons d W ih =>
    simp only [toks, tsum, List.foldr_cons, List.length_cons, cls] at ih ⊢
    cases d <;> dsimp [ta, tb, cl] <;> omega

theorem len_toks (W : List dg) : (toks W).length = 2 * W.length := by
  induction W with
  | nil => rfl
  | cons d W ih => simp [toks, ih]; omega

theorem cls_rep (REP W1 : List dg) (h : toks (D2 :: REP) = 3 :: (toks W1 ++ [2])) :
    cls REP = cls W1 ∧ REP.length = W1.length := by
  have T := congrArg tsum h
  have L := congrArg List.length h
  change 3 + (2 + tsum (toks REP)) = 3 + tsum (toks W1 ++ [2]) at T
  rw [tsum_app] at T
  change 3 + (2 + tsum (toks REP)) = 3 + (tsum (toks W1) + 2) at T
  simp only [toks, List.length_cons, List.length_nil, List.length_append, len_toks] at L
  have CR := cls_toks REP
  have CW := cls_toks W1
  omega

theorem cls_lone (W ws : List dg) (h : toks (W ++ [Dm]) = 2 :: (toks ws ++ [3])) : cls W =
    cls ws := by
  have T := congrArg tsum h
  have L := congrArg List.length h
  rw [toks_app, tsum_app] at T
  rw [toks_app, List.length_append] at L
  change tsum (toks W) + 5 = 2 + tsum (toks ws ++ [3]) at T
  rw [tsum_app] at T
  change tsum (toks W) + 5 = 2 + (tsum (toks ws) + 3) at T
  simp only [toks, List.length_cons, List.length_nil, List.length_append, len_toks] at L
  have C1 := cls_toks W
  have C2 := cls_toks ws
  omega

theorem pow4_lin (n : ℕ) : 6 * (n : ℤ) + 13 ≤ (4 : ℤ) ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow4_S (n + 2)]
    push_cast
    omega

theorem ev_prog {tm : Machine (Fin 2) (Fin 6)} {c c' : Cfg (Fin 2) (Fin 6)}
    (h : c [tm]⊢* c') (hs : c.q ≠ c'.q) : c [tm]⊢⁺ c' := by
  obtain ⟨n, hn⟩ := h
  rcases n with _ | n
  · cases hn
    exact False.elim (hs rfl)
  · exact ⟨n + 1, Nat.succ_pos n, hn⟩

theorem zeros_shift (a b : ℕ) (X : side) (h : a + 4 = b + 1) :
    (([0] : zF) ^ a) +> [0, 0, 0, 0] +> X = (([0] : zF) ^ b) +> [0] +> X := by
  change (([0] : zF) ^ a) +> (([0] : zF) ^ 4) +> X = (([0] : zF) ^ b) +> (([0] : zF) ^ 1) +> X
  rw [← Str_app_assoc, ← Str_app_assoc, ← lpow_add, ← lpow_add, h]

theorem pow4_add (a b : ℕ) : (4 : ℤ) ^ (a + b) = (4 : ℤ) ^ a * (4 : ℤ) ^ b := by
  rw [pow_add]

theorem pow4_ge (n : ℕ) : (n : ℤ) + 1 ≤ (4 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; push_cast; omega

theorem p4nat (j : ℕ) : ((4 ^ j : ℕ) : ℤ) = (4 : ℤ) ^ j := by
  push_cast; rfl

theorem p4nat_ge (j : ℕ) : j + 1 ≤ 4 ^ j := by
  have := pow4_ge j
  rw [← p4nat] at this
  omega

theorem lv_y2 (X : List dg) (n : ℕ) :
    lv (X ++ List.replicate n D2) = (lv X + 2) * (4 : ℤ) ^ n - 2 := by
  rw [lv_app, lv_rep2, List.length_replicate]
  ring

theorem wv_from_lv (w : List dg) : 3 * wv w = lv w - (4 : ℤ) ^ w.length := by
  unfold lv; ring

theorem wv_dm_neg (X : List dg) : wv (Dm :: X) ≤ -1 := by
  rw [wv_cons]; have := wv_le3 X; dsimp [dv]; omega

theorem zeros_inf (k : ℕ) : (([0] : zF) ^ k) +> z0inf = z0inf := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_list]; simp [ih]


section Counter

variable [S : TranslatedCounterSpec]

def Steps (c₁ c₂ : Cfg (Fin 2) (Fin 6)) : Prop := c₁ [S.tm]⊢* c₂

local infix:50 " ==>* " => Steps
local infix:50 " ==>+ " => fun c₁ c₂ => c₁ [S.tm]⊢⁺ c₂

@[refl] theorem Steps_refl (c : Cfg (Fin 2) (Fin 6)) : c ==>* c := ⟨0, rfl⟩
theorem Steps_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ ==>* c₂) (h₂ : c₂ ==>* c₃) :
    c₁ ==>* c₃ :=
  stepStar_trans h₁ h₂

local macro "follow " e:term : tactic => `(tactic| refine Steps_trans ($e) ?_)
theorem erases (ds : List dg) (l r : side) :
    (lstack ds l ⟪S.SA⟫> [0, 0, 0, 0] +> r) ==>* (l ⟪S.SA⟫> [0] +> Ers ds +> r) := by
  induction ds generalizing l r with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [lstack, Ers]
    follow (S.erase1 d (lstack ds l) r)
    rw [Er_split]
    follow (ih l (Er' d +> r))
    rw [Str_app_assoc]

theorem exit3 (d1 : dg) (l r : side) (h : d1 = D0 ∨ d1 = D2) :
    (l <~ dec d1 ⟪C⟫> [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r) ==>* (l <~ EX3 d1 ⟪C⟫> r) := by
  rcases h with rfl | rfl
  · exact S.exit3_0 l r
  · exact S.exit3_2 l r

theorem trig (d1 e : dg) (l r : side) (h : (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2)) :
    (l <~ dec d1 ⟪C⟫> [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] +> r) ==>*
      (l <~ [1] ⟪S.SA⟫> [0] +> Er e +> [1, 1, 1, 1, 1, 1, 1] +> r) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.trig_m l r
  · exact S.trig_1 l r

theorem fire2d (ds : List dg) (dh : dg) (l r : side) (h : dh = D0 ∨ dh = D2) :
    (decstack (ds ++ [dh]) l ⟪C⟫> bt D3 +> [1] +> r) ==>*
      (decstack (ds ++ [sc dh, Dm]) l ⟪C⟫> r) := by
  have hassoc : ds ++ [sc dh, Dm] = (ds ++ [sc dh]) ++ [Dm] := by simp [List.append_assoc]
  rw [hassoc, decstack_app, decstack_app, decstack_app]
  rcases h with rfl | rfl <;> dsimp only [sc]
  · change (decstack ds l <~ [1, 1, 0, 1] <~ [1, 0] ⟪C⟫> bt D3 +> [1] +> r) ==>* _
    follow (S.fire2 (decstack ds l <~ [1, 1, 0, 1]) r)
    rfl
  · change (decstack ds l <~ [1, 1, 1, 0, 1] <~ [1, 0] ⟪C⟫> bt D3 +> [1] +> r) ==>* _
    follow (S.fire2 (decstack ds l <~ [1, 1, 1, 0, 1]) r)
    rfl

theorem fire3 (dh e : dg) (l r : side) (h : (dh = Dm ∧ e = D0) ∨ (dh = D1 ∧ e = D2)) :
    (l <~ dec dh ⟪C⟫> bt D3 +> r) ==>* (l <~ [1] ⟪S.SA⟫> [0] +> Er e +> [1, 1, 1, 0] +> r) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.fire3_m (l <~ [1]) r
  · exact S.fire3_1 (l <~ [1]) r

theorem turnB (tp : top) (l r : side) (h : topok tp) :
    (base tp l ⟪S.SA⟫> [0, 0, 0, 0] +> r) ==>* (l <~ [1, 1, 1] <~ TB tp ⟪C⟫> [1, 1] +> r) := by
  rcases h with rfl | rfl | rfl <;> dsimp only [base, TB]
  · follow (S.erase1 D1 (l <~ [0]) r)
    rw [Er_split]
    follow (S.turn1 l r)
    rfl
  · follow (S.erase1 D2 (l <~ [0]) r)
    rw [Er_split]
    follow (S.turn2 l r)
    rfl
  · exact S.turnL l r

theorem back (tp : top) (ds : List dg) (W : side) (e : dg) (R : side) (htp : topok tp) :
    (decstack ds (W <~ TB tp) <~ [1] ⟪S.SA⟫> [0] +> Er e +> R) ==>*
      (W <~ [1, 1, 1] <~ TB tp ⟪C⟫> [1, 1] +> Ercat ds.reverse +> Er' e +> R) := by
  rw [dec_l, TB_base tp W (topok_tb tp htp), Er_split]
  follow (erases ds.reverse (base tp W) (Er' e +> R))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB tp W (Ercat ds.reverse +> Er' e +> R) htp)
  rfl

theorem rpass {tp : top} {rout ds : List dg} {tx : zF} {tp' : top} {rout' : List dg}
    (W r : side) (hRP : RP tp rout ds tx tp' rout') :
    (decstack rout.reverse (W <~ TB tp) ⟪C⟫> Bt ds +> r) ==>*
      (decstack rout'.reverse (W <~ tx <~ TB tp') ⟪C⟫> r) := by
  induction hRP generalizing W r with
  | RP_nil tp rout => rfl
  | RP_can tp rout d ds tx tp' rout' hd _ ih =>
    dsimp only [Bt]
    simp only [Str_app_assoc]
    follow (S.decode1 d (decstack rout.reverse (W <~ TB tp)) (Bt ds +> r) hd)
    rw [← decstack_app, ← List.reverse_cons]
    exact ih W r
  | RP_fire tp rout dh ds tx tp' rout' hdh _ ih =>
    dsimp only [Bt]
    simp only [Str_app_assoc, List.reverse_cons]
    follow (fire2d rout.reverse dh (W <~ TB tp) (Bt ds +> r) hdh)
    have hrev : rout.reverse ++ [sc dh, Dm] = (Dm :: sc dh :: rout).reverse := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev]
    exact ih W r
  | RP_top ds tx tp' rout' _ ih =>
    dsimp only [Bt, List.reverse_nil, decstack, TB]
    simp only [Str_app_assoc]
    follow (S.fire2 (W <~ [1, 1, 1, 0, 0]) (Bt ds +> r))
    exact ih W r
  | RP_detach ds tx tp' rout' _ ih =>
    dsimp only [Bt, List.reverse_nil, decstack]
    simp only [Str_app_assoc]
    follow (S.detach W (Bt ds +> r))
    follow (ih (W <~ EXT) r)
    rw [side_app W EXT tx]
  | RP_trig tp rout dh e ds tx1 tp1 rout2 tx2 tp' rout' htp hde _ _ ih1 ih2 =>
    dsimp only [Bt]
    simp only [Str_app_assoc, List.reverse_cons]
    rw [decstack_app]
    follow (fire3 dh e (decstack rout.reverse (W <~ TB tp)) ([1] +> Bt ds +> r) hde)
    follow (back tp rout.reverse W e ([1, 1, 1, 0] +> [1] +> Bt ds +> r) htp)
    rw [List.reverse_reverse]
    have hEr : Ercat rout +> Er' e +> [1, 1, 1, 0] +> [1] +> Bt ds +> r =
        Ercat ((e :: rout).reverse).reverse +> [1, 1, 1, 0] +> [1] +> Bt ds +> r := by
      rw [List.reverse_reverse]; dsimp only [Ercat]; rw [Str_app_assoc]
    rw [hEr, dec_inputB _ _ (rev_cons_nn e rout)]
    follow (ih1 (W <~ [1, 1, 1]) ([1, 1] +> [1, 1, 1, 0] +> [1] +> Bt ds +> r))
    have hBt : [1, 1] +> [1, 1, 1, 0] +> [1] +> Bt ds +> r = Bt (Dm :: ds) +> r := by
      dsimp only [Bt, bt]; simp only [Str_app_assoc]; rfl
    rw [hBt]
    follow (ih2 (W <~ [1, 1, 1] <~ tx1) r)
    simp only [side_app]
    rfl

theorem recT_fast (l0 : side) (tp : top) (ws : List dg) (d0 : dg) (r : side) (h : d0 = D0 ∨ d0 = D2)
:
    (RecT l0 tp ws d0 ([0, 0] +> r)) ==>* (RecT l0 tp ws (sc d0) r) := by
  unfold RecT
  rcases h with rfl | rfl <;> dsimp only [lstack, sc, Rl]
  · follow (S.fast (lstack ws.reverse (base tp l0) <~ [1, 1, 0]) r)
    rfl
  · follow (S.fast (lstack ws.reverse (base tp l0) <~ [1, 1, 1, 0]) r)
    rfl

theorem pass1 (l0 : side) (tp : top) (t : dg) (ts : List dg) (d : dg) (tx : zF) (tp' : top) (rout :
List dg) (r : side)
    (htp : topok tp) (hd : d = D1 ∨ d = D3) (hRP : RP tp [] (t :: ts) tx tp' rout) :
    (RecT l0 tp (t :: ts) d ([0, 0] +> r)) ==>*
      (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp') ⟪C⟫> [1, 1] +> Zl d +> r) := by
  unfold RecT
  have hE : (lstack (d :: (t :: ts).reverse) (base tp l0) <~ [1, 0] ⟪C⟫> [0, 0] +> r) ==>*
      (lstack (t :: ts).reverse (base tp l0) ⟪S.SA⟫> [0, 0, 0, 0] +> Zl d +> r) := by
    rcases hd with rfl | rfl <;> dsimp only [lstack, Rl, Zl]
    · exact S.low1 (lstack (t :: ts).reverse (base tp l0)) r
    · exact S.low3 (lstack (t :: ts).reverse (base tp l0)) r
  follow hE
  follow (erases (t :: ts).reverse (base tp l0) (Zl d +> r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB tp l0 (Ercat (t :: ts).reverse +> Zl d +> r) htp)
  rw [dec_input, Bt_Bs]
  follow (rpass (l0 <~ [1, 1, 1]) ([1, 1] +> Zl d +> r) hRP)
  rfl

theorem recT_low1 (l0 : side) (tp : top) (t : dg) (ts : List dg) (tx : zF) (tp' : top) (rout : List
dg) (r : side)
    (htp : topok tp) (hRP : RP tp [] (t :: ts) tx tp' rout) (htp' : tbok tp') :
    (RecT l0 tp (t :: ts) D1 ([0, 0] +> r)) ==>*
      (RecT (l0 <~ [1, 1, 1] <~ tx) tp' rout.reverse D2 r) := by
  follow (pass1 l0 tp t ts D1 tx tp' rout r htp (Or.inl rfl) hRP)
  dsimp only [Zl]
  follow (S.lowexit1 (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp')) r)
  change (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp') <~ [1] <~ Rl D2 <~
    [1, 0] ⟪C⟫> r) ==>* _
  unfold RecT
  rw [dec_l, TB_base tp' _ htp', List.reverse_reverse]
  rfl

theorem recT_low3 (l0 : side) (tp : top) (t : dg) (ts : List dg) (tx : zF) (tp' : top) (d1 : dg)
(rout : List dg) (r : side)
    (htp : topok tp) (hd1 : d1 = D0 ∨ d1 = D2)
    (hRP : RP tp [] (t :: ts) tx tp' (d1 :: rout)) (htp' : tbok tp') :
    (RecT l0 tp (t :: ts) D3 ([0, 0] +> r)) ==>*
      (RecT (l0 <~ [1, 1, 1] <~ tx) tp' (rout.reverse ++ [sc d1]) D0 r) := by
  follow (pass1 l0 tp t ts D3 tx tp' (d1 :: rout) r htp (Or.inr rfl) hRP)
  rw [List.reverse_cons]
  dsimp only [Zl]
  rw [decstack_app]
  follow (exit3 d1 (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp')) r hd1)
  unfold RecT
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rcases hd1 with rfl | rfl <;> dsimp only [sc]
  · change (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp') <~ [1] <~ Rl D1 <~ Rl D0 <~
      [1, 0] ⟪C⟫> r) ==>* _
    rw [dec_l, TB_base tp' _ htp', List.reverse_reverse]
    rfl
  · change (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp') <~ [1] <~ Rl D3 <~ Rl D0 <~
      [1, 0] ⟪C⟫> r) ==>* _
    rw [dec_l, TB_base tp' _ htp', List.reverse_reverse]
    rfl

theorem recT_trans (l0 : side) (tp : top) (t : dg) (ts : List dg) (tx : zF) (tp1 : top)
    (d1 e : dg) (rout : List dg) (tx2 : zF) (tp' : top) (rout2 : List dg) (r : side)
    (htp : topok tp) (hde : (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2))
    (hRP : RP tp [] (t :: ts) tx tp1 (d1 :: rout)) (htp1 : topok tp1)
    (hRP2 : RP tp1 [] (e :: rout).reverse tx2 tp' rout2) (htp' : tbok tp') :
    (RecT l0 tp (t :: ts) D3 ([0, 0] +> r)) ==>*
      (RecT (l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2) tp' rout2.reverse D0 r) := by
  follow (pass1 l0 tp t ts D3 tx tp1 (d1 :: rout) r htp (Or.inr rfl) hRP)
  rw [List.reverse_cons]
  dsimp only [Zl]
  rw [decstack_app]
  follow (trig d1 e (decstack rout.reverse (l0 <~ [1, 1, 1] <~ tx <~ TB tp1)) r hde)
  follow (back tp1 rout.reverse (l0 <~ [1, 1, 1] <~ tx) e ([1, 1, 1, 1, 1, 1, 1] +> r) htp1)
  rw [List.reverse_reverse]
  have hEr : Ercat rout +> Er' e +> [1, 1, 1, 1, 1, 1, 1] +> r =
      Ercat ((e :: rout).reverse).reverse +> [1, 1, 1, 1, 1, 1, 1] +> r := by
    rw [List.reverse_reverse]; dsimp only [Ercat]; rw [Str_app_assoc]
  rw [hEr, dec_inputB _ _ (rev_cons_nn e rout)]
  follow (rpass (l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1]) ([1, 1] +> [1, 1, 1, 1, 1, 1, 1] +> r) hRP2)
  follow (S.exitT (decstack rout2.reverse (l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2 <~ TB tp')) r)
  change (decstack rout2.reverse (l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2 <~ TB tp') <~ [1] <~
    Rl D0 <~ [1, 0] ⟪C⟫> r) ==>* _
  unfold RecT
  rw [dec_l, TB_base tp' _ htp', List.reverse_reverse]
  rfl

theorem recT_low1_0 (l0 : side) (tp : top) (r : side) (htp : topok tp) :
    (RecT l0 tp [] D1 ([0, 0] +> r)) ==>* (RecT (l0 <~ [1, 1, 1]) tp [] D2 r) := by
  unfold RecT
  dsimp only [List.reverse_nil, lstack, Rl]
  follow (S.low1 (base tp l0) r)
  follow (turnB tp l0 ([0, 1, 1, 1, 1, 1, 1, 1] +> r) htp)
  follow (S.lowexit1 (l0 <~ [1, 1, 1] <~ TB tp) r)
  change (l0 <~ [1, 1, 1] <~ TB tp <~ [1] <~ Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [TB_base tp _ (topok_tb tp htp)]
  rfl

theorem eras (n : ℕ) (l r : side) :
    (l <~ (([1] : zF) ^ n) <⟪S.SA⟫ r) ==>* (l <⟪S.SA⟫ (([0] : zF) ^ n) +> r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    change ((l <~ (([1] : zF) ^ n)) <~ [1] <⟪S.SA⟫ r) ==>* _
    follow (S.era1 (l <~ (([1] : zF) ^ n)) r)
    follow (ih l ([0] +> r))
    rw [lpow_shift1]
    rfl

theorem ovf_top (ds : List dg) (l R : side) :
    (lstack ds (base (TDig D3) (l <~ [1])) ⟪S.SA⟫> [0, 0, 0, 0] +> R) ==>*
      (l <⟪S.SA⟫ OVT +> Ercat ds +> R) := by
  follow (erases ds (base (TDig D3) (l <~ [1])) R)
  dsimp only [base]
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (S.erase1 D3 (l <~ [1] <~ [0]) (Ercat ds +> R))
  rw [Er_split]
  follow (S.top3 l (Ercat ds +> R))
  rfl

theorem recT_ovf (l : side) (n : ℕ) (ws : List dg) (d0 : dg) (r : side) (hd0 : d0 = D1 ∨ d0 = D3) :
    (RecT (l <~ (([1] : zF) ^ n) <~ [1]) (TDig D3) ws d0 ([0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ n) +> OVT +> Ercat ws.reverse +> Zl d0 +> r) := by
  unfold RecT
  rcases hd0 with rfl | rfl <;> dsimp only [lstack, Rl, Zl]
  · follow (S.low1 (lstack ws.reverse (base (TDig D3) (l <~ (([1] : zF) ^ n) <~ [1]))) r)
    follow (ovf_top ws.reverse (l <~ (([1] : zF) ^ n)) ([0, 1, 1, 1, 1, 1, 1, 1] +> r))
    follow (eras n l (OVT +> Ercat ws.reverse +> [0, 1, 1, 1, 1, 1, 1, 1] +> r))
    rfl
  · follow (S.low3 (lstack ws.reverse (base (TDig D3) (l <~ (([1] : zF) ^ n) <~ [1]))) r)
    follow (ovf_top ws.reverse (l <~ (([1] : zF) ^ n)) ([0, 0, 1, 1, 1, 1, 1, 1, 1] +> r))
    follow (eras n l (OVT +> Ercat ws.reverse +> [0, 0, 1, 1, 1, 1, 1, 1, 1] +> r))
    rfl

omit S in
theorem ones3 (a b : ℕ) (l : side) :
    l <~ (([1] : zF) ^ b) <~ [1, 1, 1] <~ (([1] : zF) ^ a) =
      l <~ (([1] : zF) ^ (a + (2 + b))) <~ [1] := by
  change l <~ (([1] : zF) ^ b) <~ (([1] : zF) ^ 3) <~ (([1] : zF) ^ a) =
    l <~ (([1] : zF) ^ (a + (2 + b))) <~ (([1] : zF) ^ 1)
  rw [side_app, side_app, side_app, ← lpow_add, ← lpow_add, ← lpow_add]
  congr 2; omega

theorem recT_trans_ovf (l : side) (n : ℕ) (tp : top) (t : dg) (ts : List dg) (tx : zF)
    (d1 e : dg) (rout : List dg) (k : ℕ) (r : side)
    (htp : tp = TDig D1 ∨ tp = TDig D2)
    (hde : (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2))
    (hRP : RP tp [] (t :: ts) tx (TDig D3) (d1 :: rout))
    (htx : tx = ([1] : zF) ^ k) :
    (RecT (l <~ (([1] : zF) ^ n)) tp (t :: ts) D3 ([0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (k + (2 + n))) +> OVT +> Ercat rout +> Er' e +>
        [1, 1, 1, 1, 1, 1, 1] +> r) := by
  have htp' : topok tp := by
    rcases htp with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  follow (pass1 (l <~
    (([1] : zF) ^ n)) tp t ts D3 tx (TDig D3) (d1 :: rout) r htp' (Or.inr rfl) hRP)
  rw [List.reverse_cons]
  dsimp only [Zl]
  rw [decstack_app]
  follow
    (trig d1 e (decstack rout.reverse (l <~ (([1] : zF) ^ n) <~ [1, 1, 1] <~ tx <~
      TB (TDig D3))) r hde)
  rw [dec_l, List.reverse_reverse, TB_base (TDig D3) _ (Or.inr (Or.inr (Or.inl rfl))), Er_split]
  subst htx
  rw [ones3 k n l]
  follow (ovf_top rout (l <~ (([1] : zF) ^ (k + (2 + n)))) (Er' e +> [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (eras (k + (2 + n)) l (OVT +> Ercat rout +> Er' e +> [1, 1, 1, 1, 1, 1, 1] +> r))
  rfl

theorem sweep (ks : List ℕ) (l R : side) :
    (S2T ks l <⟪S.SA⟫ [0, 0, 0] +> R) ==>* (l <⟪S.SA⟫ [0, 0, 0] +> S3B ks +> R) := by
  induction ks generalizing R with
  | nil => rfl
  | cons k ks ih =>
    dsimp only [S2T, S3B]
    have h1 : (S2T ks l <~ (([1] : zF) ^ (k + 2)) <~ [0, 1, 1, 0] <⟪S.SA⟫ [0, 0, 0] +> R) =
        (S2T ks l <~ (([1] : zF) ^ (k + 1)) <~ [1, 1, 0, 1] ⟪S.SA⟫> [0, 0, 0, 0] +> R) := by
      simp only [pow_succ_list, List.singleton_append, listblank_append_cons,
        Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      rfl
    rw [h1]
    follow (S.mark (S2T ks l <~ (([1] : zF) ^ (k + 1))) R)
    have h2 : (S2T ks l <~ (([1] : zF) ^ (k + 1)) ⟪S.SA⟫> [1, 0, 1, 1, 1, 1, 1, 1] +> R) =
        (S2T ks l <~ (([1] : zF) ^ (k + 2)) <⟪S.SA⟫ [0, 1, 1, 1, 1, 1, 1] +> R) := by
      simp only [pow_succ_list, List.singleton_append, listblank_append_cons,
        Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
    rw [h2]
    follow (eras (k + 2) (S2T ks l) ([0, 1, 1, 1, 1, 1, 1] +> R))
    have hshift : (([0] : zF) ^ (k + 2)) +> [0, 1, 1, 1, 1, 1, 1] +> R =
        [0, 0, 0] +> ((([0] : zF) ^ k) +> [1, 1, 1, 1, 1, 1] +> R) := by
      change [0] +> ([0] +> ((([0] : zF) ^ k) +> ([0] +> ([1, 1, 1, 1, 1, 1] +> R)))) =
        [0] +> ([0] +> ([0] +> ((([0] : zF) ^ k) +> ([1, 1, 1, 1, 1, 1] +> R))))
      rw [← lpow_shift1 0 k ([1, 1, 1, 1, 1, 1] +> R)]
    rw [hshift]
    follow (ih ((([0] : zF) ^ k) +> [1, 1, 1, 1, 1, 1] +> R))
    simp only [Str_app_assoc]
    rfl

theorem s2end (k : ℕ) (ks : List ℕ) (l r : side) :
    (RecT (S2T (k :: ks) l <~ [1, 1]) TLone [] D3 ([0, 0, 0, 0, 0, 0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ [0, 0, 0] +> S3B (k :: ks) +> [0, 0, 0, 0, 0, 0] +> S.EXR +> r) := by
  unfold RecT
  dsimp only [S2T, List.reverse_nil, lstack, base, Rl]
  follow (S.exhaust (S2T ks l <~ (([1] : zF) ^ (k + 2))) r)
  have h1 : (S2T ks l <~ (([1] : zF) ^ (k + 2)) <~
    [1, 1, 0] ⟪S.SA⟫> [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] +> (S.EXR +> r)) =
      (S2T (k :: ks) l <⟪S.SA⟫ [0, 0, 0] +> ([0, 0, 0, 0, 0, 0] +> S.EXR +> r)) := by
    simp [S2T]
  rw [h1]
  follow (sweep (k :: ks) l ([0, 0, 0, 0, 0, 0] +> S.EXR +> r))
  rfl

theorem recT_absorb (l0 : side) (tp : top) (ws : List dg) (d0 : dg) (r : side) :
    (RecT l0 tp ws d0 ([1, 1, 1, 1, 1, 1] +> r)) ==>* (RecT l0 tp (ws ++ [d0]) D0 r) := by
  unfold RecT
  rw [List.reverse_append]
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, lstack,
    Rl]
  follow (S.absorb (lstack (d0 :: ws.reverse) (base tp l0)) r)
  rfl

theorem incf_sound (n : ℕ) (tp : top) (ws : List dg) (d0 : dg) (g : zF) (tp' : top) (ws' : List dg)
(d0' : dg)
    (l0 r : side) (h : incf n tp ws d0 = some (g, tp', ws', d0')) :
    (RecT l0 tp ws d0 ([0, 0] +> r)) ==>* (RecT (l0 <~ g) tp' ws' d0' r) := by
  cases d0 with
  | Dm => contradiction
  | D0 =>
    simp only [incf, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact recT_fast l0 tp ws D0 r (Or.inl rfl)
  | D1 =>
    dsimp only [incf] at h
    cases h_tp : topokb tp with
    | false => simp [h_tp] at h
    | true =>
      simp only [h_tp, ↓reduceIte] at h
      cases ws with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact recT_low1_0 l0 tp r (topokb_ok tp h_tp)
      | cons t ts =>
        dsimp only at h
        rcases h_rpf : rpf n tp [] (t :: ts) with _ | ⟨tx, tp1, rout⟩
        · simp [h_rpf] at h
        · rw [h_rpf] at h
          dsimp only at h
          cases h_tb : tbokb tp1 with
          | false => simp [h_tb] at h
          | true =>
            simp only [h_tb, ↓reduceIte] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            rw [← side_app]
            exact recT_low1 l0 tp t ts tx tp1 rout r (topokb_ok tp h_tp)
              (rpf_sound n tp [] (t :: ts) tx tp1 rout h_rpf) (tbokb_ok tp1 h_tb)
  | D2 =>
    simp only [incf, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact recT_fast l0 tp ws D2 r (Or.inr rfl)
  | D3 =>
    dsimp only [incf] at h
    cases h_tp : topokb tp with
    | false => simp [h_tp] at h
    | true =>
      simp only [h_tp, ↓reduceIte] at h
      cases ws with
      | nil => contradiction
      | cons t ts =>
        dsimp only at h
        rcases h_rpf : rpf n tp [] (t :: ts) with _ | ⟨tx, tp1, _ | ⟨d1, rout⟩⟩
        · simp [h_rpf] at h
        · simp [h_rpf] at h
        · rw [h_rpf] at h
          dsimp only at h
          cases d1 with
          | Dm =>
            cases h_tp1 : topokb tp1 with
            | false => simp [h_tp1] at h
            | true =>
              simp only [h_tp1, ↓reduceIte] at h
              rcases h_rpf2 : rpf n tp1 [] (sc Dm :: rout).reverse with _ | ⟨tx2, tp2, rout2⟩
              · rw [h_rpf2] at h; contradiction
              · rw [h_rpf2] at h
                dsimp only at h
                cases h_tb : tbokb tp2 with
                | false => simp [h_tb] at h
                | true =>
                  simp only [h_tb, ↓reduceIte] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  have hside : l0 <~ (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1]) =
                      l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2 := by
                    simp only [side_app, List.append_assoc]
                  rw [hside]
                  exact recT_trans l0 tp t ts tx tp1 Dm D0 rout tx2 tp2 rout2 r
                    (topokb_ok tp h_tp) (Or.inl ⟨rfl, rfl⟩)
                    (rpf_sound n tp [] (t :: ts) tx tp1 (Dm :: rout) h_rpf)
                    (topokb_ok tp1 h_tp1)
                    (rpf_sound n tp1 [] (D0 :: rout).reverse tx2 tp2 rout2 h_rpf2)
                    (tbokb_ok tp2 h_tb)
          | D0 =>
            cases h_tb : tbokb tp1 with
            | false => simp [h_tb] at h
            | true =>
              simp only [h_tb, ↓reduceIte] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              rw [← side_app]
              exact recT_low3 l0 tp t ts tx tp1 D0 rout r
                (topokb_ok tp h_tp) (Or.inl rfl)
                (rpf_sound n tp [] (t :: ts) tx tp1 (D0 :: rout) h_rpf)
                (tbokb_ok tp1 h_tb)
          | D1 =>
            cases h_tp1 : topokb tp1 with
            | false => simp [h_tp1] at h
            | true =>
              simp only [h_tp1, ↓reduceIte] at h
              rcases h_rpf2 : rpf n tp1 [] (sc D1 :: rout).reverse with _ | ⟨tx2, tp2, rout2⟩
              · rw [h_rpf2] at h; contradiction
              · rw [h_rpf2] at h
                dsimp only at h
                cases h_tb : tbokb tp2 with
                | false => simp [h_tb] at h
                | true =>
                  simp only [h_tb, ↓reduceIte] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  have hside : l0 <~ (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1]) =
                      l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2 := by
                    simp only [side_app, List.append_assoc]
                  rw [hside]
                  exact recT_trans l0 tp t ts tx tp1 D1 D2 rout tx2 tp2 rout2 r
                    (topokb_ok tp h_tp) (Or.inr ⟨rfl, rfl⟩)
                    (rpf_sound n tp [] (t :: ts) tx tp1 (D1 :: rout) h_rpf)
                    (topokb_ok tp1 h_tp1)
                    (rpf_sound n tp1 [] (D2 :: rout).reverse tx2 tp2 rout2 h_rpf2)
                    (tbokb_ok tp2 h_tb)
          | D2 =>
            cases h_tb : tbokb tp1 with
            | false => simp [h_tb] at h
            | true =>
              simp only [h_tb, ↓reduceIte] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              rw [← side_app]
              exact recT_low3 l0 tp t ts tx tp1 D2 rout r
                (topokb_ok tp h_tp) (Or.inr rfl)
                (rpf_sound n tp [] (t :: ts) tx tp1 (D2 :: rout) h_rpf)
                (tbokb_ok tp1 h_tb)
          | D3 => contradiction

omit S in
theorem lpow0_2 (n : ℕ) (r : side) :
    (([0] : zF) ^ (2 * (n + 1))) +> r = [0, 0] +> ((([0] : zF) ^ (2 * n)) +> r) := by
  rw [show 2 * (n + 1) = (2 * n) + 1 + 1 by omega]
  rfl

theorem incs_sound (n k : ℕ) :
    ∀ (tp : top) (ws : List dg) (d0 : dg) (g : zF) (tp' : top) (ws' : List dg) (d0' : dg)
      (l0 r : side),
      incs n k tp ws d0 = some (g, tp', ws', d0') →
      (RecT l0 tp ws d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>* (RecT (l0 <~ g) tp' ws' d0' r) := by
  induction k with
  | zero =>
    intro tp ws d0 g tp' ws' d0' l0 r h
    simp only [incs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ k ih =>
    intro tp ws d0 g tp' ws' d0' l0 r h
    dsimp only [incs] at h
    rcases h1 : incf n tp ws d0 with _ | ⟨g1, tp1, ws1, d1⟩
    · simp [h1] at h
    · rw [h1] at h
      dsimp only at h
      rcases h2 : incs n k tp1 ws1 d1 with _ | ⟨g2, tp2, ws2, d2⟩
      · simp [h2] at h
      · rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rw [lpow0_2]
        follow (incf_sound n tp ws d0 g1 tp1 ws1 d1 l0 ((([0] : zF) ^ (2 * k)) +> r) h1)
        follow (ih tp1 ws1 d1 g2 tp2 ws2 d2 (l0 <~ g1) r h2)
        rw [side_app]

theorem iinc_sound {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF}
    (l0 r : side) (hI : IInc tp ws d0 ws' d0' g) (htp : topok tp) :
    (RecT l0 tp ws d0 ([0, 0] +> r)) ==>* (RecT (l0 <~ g) tp ws' d0' r) := by
  have htb : tbok tp := topok_tb tp htp
  rcases hI with ⟨_, _, hd0⟩ | ⟨t, ts, tx, rout, hr⟩ | ⟨t, ts, tx, d1, rest, hd1, hr⟩ |
    ⟨t, ts, tx, d1, e, rest, tx2, rout2, hde, hr, hr2⟩
  · exact recT_fast l0 tp ws d0 r hd0
  · rw [← side_app]
    exact recT_low1 l0 tp t ts tx tp rout r htp hr htb
  · rw [← side_app]
    exact recT_low3 l0 tp t ts tx tp d1 rest r htp hd1 hr htb
  · have hside : l0 <~ (tx2 ++ [1, 1, 1] ++ tx ++ [1, 1, 1]) =
        l0 <~ [1, 1, 1] <~ tx <~ [1, 1, 1] <~ tx2 := by
      simp only [side_app, List.append_assoc]
    rw [hside]
    exact recT_trans l0 tp t ts tx tp d1 e rest tx2 tp rout2 r htp hde hr htp hr2 htb

theorem vlift {tp : top} {L : List dg} {d0 : dg} {n : ℕ} {L' : List dg} {d0' : dg} {K : ℕ}
    (hV : VRun tp L d0 n L' d0' K) (hdt : dtop tp) :
    ∀ (a : ℕ) (l0 r : side), K ≤ a →
      (RecT l0 tp (U a 0 ++ L) d0 ((([0] : zF) ^ (2 * n)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ (3 * K))) tp (U (a - K) 0 ++ L') d0' r) := by
  induction hV with
  | VR0 L d0 =>
    intro a l0 r _
    simp only [Nat.sub_zero, Nat.mul_zero, pow_zero_list, listblank_append_nil]
    rfl
  | VRS L d0 L1 d1 k n L2 d2 K hI hIv _ _ _ _ ih =>
    intro a l0 r ha
    have htp : topok tp := by
      rcases hdt with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    obtain ⟨k', hk', _, _, hlift⟩ := iinc_liftg (ctxW a) (fun _ => []) a hI (ctxW_ok tp a) hdt hIv
    rw [lpow1_length] at hk'
    have heq : k' = k := by omega
    subst k'
    have h0 := hlift 0 (by omega)
    unfold ctxW at h0
    simp only [Nat.sub_zero, Nat.zero_add, TR_nil] at h0
    rw [lpow0_2]
    follow (iinc_sound l0 ((([0] : zF) ^ (2 * n)) +> r) h0 htp)
    have hU : U (a - k) k ++ L1 = U (a - k) 0 ++ (List.replicate k Dm ++ L1) := by
      unfold U; simp [List.append_assoc]
    rw [hU]
    have hmul : 3 * (k + K) = 3 * K + 3 * k := by omega
    rw [hmul, ← ones_sides]
    have hsub : a - (k + K) = a - k - K := by omega
    rw [hsub]
    exact ih (a - k) (l0 <~ (([1] : zF) ^ (3 * k))) r (by omega)

theorem iinc_step {tp : top} {ws : List dg} {d0 : dg} {ws' : List dg} {d0' : dg} {g : zF}
    (l0 r : side) {c : Cfg (Fin 2) (Fin 6)}
    (hI : IInc tp ws d0 ws' d0' g) (htp : topok tp)
    (h2 : (RecT (l0 <~ g) tp ws' d0' r) ==>* c) :
    (RecT l0 tp ws d0 ([0, 0] +> r)) ==>* c :=
  stepStar_trans (iinc_sound l0 r hI htp) h2

theorem incKQ (tp : top) (Q : List dg) (hdt : dtop tp) (hQ : count3 Q = 0) :
    ∀ (k : ℕ) (ws : List dg) (d0 : dg) (l0 r : side),
      Inv ws d0 → d0 ≠ Dm →
      3 * (wv (ws ++ [d0]) + (k : ℤ)) < 2 * ((4 : ℤ) ^ (ws.length + 1) - 1) →
      ∃ ws' d0' N,
        ((RecT l0 tp (Q ++ ws) d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>*
          (RecT (l0 <~ (([1] : zF) ^ N)) tp (Q ++ ws') d0' r)) ∧
        Inv ws' d0' ∧ d0' ≠ Dm ∧ ws'.length = ws.length ∧
        wv (ws' ++ [d0']) = wv (ws ++ [d0]) + (k : ℤ) ∧
        N + cls (ws' ++ [d0']) = cls (ws ++ [d0]) + 2 * k ∧
        (sv false (ws ++ [d0]) = true → sv false (ws' ++ [d0']) = true) := by
  have htp : topok tp := by
    rcases hdt with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  intro k
  induction k with
  | zero =>
    intro ws d0 l0 r hI hd0 _
    refine ⟨ws, d0, 0, ?_, hI, hd0, rfl, by omega, by omega, id⟩
    rfl
  | succ k ih =>
    intro ws d0 l0 r hI hd0 hb
    have hc : d0 = D1 → ∃ d, d ∈ ws ∧ d ≠ D2 := by
      intro hd1; subst hd1
      rcases all2_dec ws with ha | hx
      · exfalso
        have h_all2 := all2_of ws ha
        have hA := all2_wv ws.length
        have hlen := ws.length
        rw [h_all2, wv_snoc, List.length_replicate] at hb
        rw [pow_succ] at hb
        dsimp [dv] at hb
        omega
      · exact hx
    obtain ⟨ws1, d01, N1, hII, hI1, hd1, lw1, v1, c1⟩ := iinc_exists ws d0 hdt hI hd0 hc
    obtain ⟨k1, hk1, _, _, hL⟩ :=
      iinc_liftg (fun _ => Q) (fun _ => []) N1 hII (fun _ _ => rp_copy0 tp Q hQ) hdt hI
    rw [lpow1_length] at hk1
    have hL0 := hL 0 (by omega)
    rw [TR_nil, ← hk1] at hL0
    obtain ⟨ws', d0', N2, s2, hI2, hd2, lw2, v2, c2, sv2⟩ :=
      ih ws1 d01 (l0 <~ (([1] : zF) ^ N1)) r hI1 hd1 (by rw [v1, lw1]; push_cast at hb ⊢; omega)
    refine ⟨ws', d0', N2 + N1, ?_, hI2, hd2, by omega, by push_cast; omega, by omega,
      fun hs => sv2 (iinc_sv hII hs)⟩
    rw [lpow0_2]
    follow (iinc_sound l0 ((([0] : zF) ^ (2 * k)) +> r) hL0 htp)
    rw [← ones_sides]
    exact s2

theorem count_maxQ (tp : top) (Q : List dg) (hdt : dtop tp) (hQ : count3 Q = 0)
    (k : ℕ) (ws : List dg) (d0 : dg) (l0 : side)
    (hI : Inv ws d0) (hd0 : d0 ≠ Dm)
    (hv : 3 * (wv (ws ++ [d0]) + (k : ℤ)) = 2 * (4 : ℤ) ^ (ws.length + 1) - 5) :
    ∃ N,
      (∀ r : side, (RecT l0 tp (Q ++ ws) d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ N)) tp (Q ++ List.replicate ws.length D2) D1 r)) ∧
      N + cls (List.replicate ws.length D2 ++ [D1]) = cls (ws ++ [d0]) + 2 * k := by
  have h_all : ∀ r : side, ∃ N,
      ((RecT l0 tp (Q ++ ws) d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ N)) tp (Q ++ List.replicate ws.length D2) D1 r)) ∧
      N + cls (List.replicate ws.length D2 ++ [D1]) = cls (ws ++ [d0]) + 2 * k := by
    intro r
    obtain ⟨ws', d0', N, hs, hI', _, hl, hw, hc, _⟩ :=
      incKQ tp Q hdt hQ k ws d0 l0 r hI hd0 (by omega)
    have hE : ws' ++ [d0'] = List.replicate ws.length D2 ++ [D1] := by
      apply inv_unique (ws' ++ [d0']) (List.replicate ws.length D2 ++ [D1]) false
      · simp [hl]
      · exact Inv_word ws' d0' hI'
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [List.mem_replicate] at hx; rw [hx.2]; exact Or.inr (Or.inr rfl)
        · rw [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl rfl)
      · rw [hw, wv_snoc (List.replicate ws.length D2) D1]
        have hA := all2_wv ws.length
        rw [pow_succ] at hv
        dsimp [dv]
        omega
    have h_inj := List.append_inj hE (by simp [hl])
    rcases h_inj with ⟨rfl, h_d0⟩
    simp only [List.cons.injEq, and_true] at h_d0
    subst h_d0
    exact ⟨N, hs, hc⟩
  obtain ⟨N0, _, c0⟩ := h_all z0inf
  refine ⟨N0, fun r => ?_, c0⟩
  obtain ⟨N, hs, hc⟩ := h_all r
  have heq : N0 = N := by omega
  subst heq
  exact hs

omit S in
theorem inv_m2 : Inv [Dm] D2 := by decide

omit S in
theorem zeros_split (a b : ℕ) (r : side) :
    (([0] : zF) ^ (a + b)) +> r = (([0] : zF) ^ a) +> (([0] : zF) ^ b) +> r := by
  rw [lpow_add, Str_app_assoc]

omit S in
theorem ones_join (l : side) (a b : ℕ) :
    l <~ (([1] : zF) ^ a) <~ (([1] : zF) ^ b) = l <~ (([1] : zF) ^ (a + b)) := by
  rw [ones_sides]; congr 2; omega

theorem climb_startQ (tp : top) (Q : List dg) (a : ℕ) (l0 r : side)
    (hdt : dtop tp) (hQ : count3 Q = 0) :
    (RecT l0 tp (Q ++ List.replicate (a + 2) D2) D1 ((([0] : zF) ^ 10) +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 9)) tp (Q ++ U a 0 ++ [Dm]) D2 r) := by
  have htp : topok tp := by
    rcases hdt with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have hc : ∀ n : ℕ, RP tp [] (Q ++ List.replicate n D2) [] tp (Q ++ List.replicate n D2).reverse :=
    by
    intro n
    rw [← List.append_nil (Q ++ List.replicate n D2).reverse]
    apply rp_copy
    rw [count3_app, hQ, count3_repeat2]
  have hn : ∀ n : ℕ, Q ++ List.replicate (n + 1) D2 ≠ [] := by
    intro n; rw [List.replicate_succ]; exact app_cons_nn Q D2 _
  have I1 : IInc tp (Q ++ List.replicate (a + 2) D2) D1 (Q ++
    List.replicate (a + 2) D2) D2 [1, 1, 1] := by
    have h :=
      II_low1' tp (Q ++ List.replicate (a + 2) D2) [] (Q ++
        List.replicate (a + 2) D2).reverse (hn (a + 1)) (hc (a + 2))
    simpa [List.reverse_reverse] using h
  have I2 : IInc tp (Q ++ List.replicate (a + 2) D2) D2 (Q ++ List.replicate (a + 2) D2) D3 [] :=
    IInc.II_fast _ D2 (Or.inr rfl)
  have I3 : IInc tp (Q ++ List.replicate (a + 2) D2) D3 (Q ++ List.replicate (a + 1) D2 ++
    [D3]) D0 [1, 1, 1] := by
    have hR : RP tp [] (Q ++
      List.replicate (a + 2) D2) [] tp (D2 :: (Q ++ List.replicate (a + 1) D2).reverse) := by
      have heq1 : Q ++ List.replicate (a + 2) D2 = (Q ++ List.replicate (a + 1) D2) ++ [D2] := by
        rw [← repeat_app1 D2 (a + 1), List.append_assoc]
      have heq2 : D2 :: (Q ++ List.replicate (a + 1) D2).reverse =
        ((Q ++ List.replicate (a + 1) D2) ++ [D2]).reverse ++ [] := by
        simp [List.reverse_append]
      rw [heq1, heq2]
      apply rp_copy
      rw [count3_app, count3_app, hQ, count3_repeat2]; rfl
    have h :=
      II_low3' tp (Q ++ List.replicate (a + 2) D2) [] D2 (Q ++
        List.replicate (a + 1) D2).reverse (hn (a + 1)) (Or.inr rfl) hR
    simpa [List.reverse_reverse, sc, List.append_assoc] using h
  have I4 : IInc tp (Q ++ List.replicate (a + 1) D2 ++ [D3]) D0 (Q ++ List.replicate (a + 1) D2 ++
    [D3]) D1 [] :=
    IInc.II_fast _ D0 (Or.inl rfl)
  have I5 : IInc tp (Q ++ List.replicate (a + 1) D2 ++ [D3]) D1 (Q ++ U a 0 ++ [Dm]) D2 [1, 1, 1] :=
    by
    have hR : RP tp [] (Q ++ List.replicate (a + 1) D2 ++ [D3]) [] tp (Q ++ U a 0 ++
      [Dm]).reverse := by
      rw [List.append_assoc]
      apply rp_pre tp Q hQ
      rw [List.append_nil]
      have hrev : (Q ++ U a 0 ++ [Dm]).reverse = (U a 1).reverse ++ Q.reverse := by
        unfold U; simp [List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [U] using rp_waveR tp Q.reverse a 0
    have hnn : Q ++ List.replicate (a + 1) D2 ++ [D3] ≠ [] := by
      rw [List.replicate_succ, List.append_assoc]; exact app_cons_nn Q D2 _
    have h :=
      II_low1' tp (Q ++ List.replicate (a + 1) D2 ++ [D3]) [] (Q ++ U a 0 ++ [Dm]).reverse hnn hR
    simpa [List.reverse_reverse] using h
  change (RecT l0 tp (Q ++ List.replicate (a + 2) D2) D1 ([0, 0] +> [0, 0] +> [0, 0] +> [0, 0] +>
    [0, 0] +> r)) ==>* _
  refine iinc_step l0 _ I1 htp ?_
  refine iinc_step _ _ I2 htp ?_
  refine iinc_step _ _ I3 htp ?_
  refine iinc_step _ _ I4 htp ?_
  refine iinc_step _ _ I5 htp ?_
  rfl

theorem replay (Cf : side → Cfg (Fin 2) (Fin 6)) (N : ℕ)
    (ih : ∀ r : side, (z0inf ⟪A⟫> (([0] : zF) ^ N) +> r) ==>* Cf r)
    (Z : ℕ) (X : side) (hN : N ≤ Z + 2) :
    (z0inf <⟪S.SA⟫ (([0] : zF) ^ (Z + 1)) +> X) ==>* Cf ((([0] : zF) ^ (Z + 2 - N)) +> X) := by
  change (z0inf <⟪S.SA⟫ [0] +> ((([0] : zF) ^ Z) +> X)) ==>* _
  follow (S.seed ((([0] : zF) ^ Z) +> X))
  have heq : [0, 0] +> ((([0] : zF) ^ Z) +> X) =
    (([0] : zF) ^ N) +> ((([0] : zF) ^ (Z + 2 - N)) +> X) := by
    change (([0] : zF) ^ 2) +> ((([0] : zF) ^ Z) +> X) = _
    rw [← Str_app_assoc, ← Str_app_assoc, ← lpow_add, ← lpow_add, show 2 + Z = N + (Z + 2 - N) by
      omega]
  rw [heq]
  exact ih _

def S2L (l0 : side) (tp : top) (ws : List dg) (d0 : dg) : side :=
  lstack (d0 :: ws.reverse) (base tp l0) <~ [0, 0] <~ [1, 1, 0, 1, 1, 1]

omit S in
theorem tblone : tbok TLone := Or.inr (Or.inr (Or.inr rfl))

theorem s1_open (l0 : side) (tp : top) (ws : List dg) (d0 : dg) (D : List dg) (R : side) (hD : D ≠
[]) :
    (RecT l0 tp ws d0 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat D.reverse +> R)) ==>*
      (S2L l0 tp ws d0 <~ [1, 1, 0, 0] ⟪C⟫> Bt D +> [1, 1] +> R) := by
  unfold RecT S2L
  change (lstack (d0 :: ws.reverse) (base tp l0) <~ [1, 0] ⟪C⟫>
    [0, 1, 1, 1, 1, 1, 1, 1, 0, 1] +> ([1, 1] +> Ercat D.reverse +> R)) ==>* _
  rw [dec_inputB D R hD]
  exact S.opening (lstack (d0 :: ws.reverse) (base tp l0)) (Bt D +> [1, 1] +> R)

theorem s1_low1 (l0 : side) (tp : top) (ws : List dg) (d0 : dg) (D : List dg) (r : side)
    (hD : D ≠ []) (h3 : count3 D = 0) :
    (RecT l0 tp ws d0 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat D.reverse +> Zl D1 +>
      r)) ==>*
      (RecT (S2L l0 tp ws d0) TLone D D2 r) := by
  follow (s1_open l0 tp ws d0 D (Zl D1 +> r) hD)
  follow (rpass (S2L l0 tp ws d0) ([1, 1] +> Zl D1 +> r) (rp_copy TLone D h3 []))
  rw [List.append_nil, List.reverse_reverse]
  dsimp only [Zl]
  follow (S.lowexit1 (decstack D (S2L l0 tp ws d0 <~ [] <~ TB TLone)) r)
  change (decstack D (S2L l0 tp ws d0 <~ TB TLone) <~ [1] <~ Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ tblone]
  rfl

theorem s1_m1 (l0 : side) (tp : top) (ws : List dg) (d0 : dg) (D : List dg) (r : side)
    (hD : D ≠ []) (h3 : count3 D = 0) :
    (RecT l0 tp ws d0 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat D.reverse +>
      [1, 1, 1, 1, 1, 1, 1] +> r)) ==>*
      (RecT (S2L l0 tp ws d0) TLone D D0 r) := by
  follow (s1_open l0 tp ws d0 D ([1, 1, 1, 1, 1, 1, 1] +> r) hD)
  follow (rpass (S2L l0 tp ws d0) ([1, 1] +> [1, 1, 1, 1, 1, 1, 1] +> r) (rp_copy TLone D h3 []))
  rw [List.append_nil, List.reverse_reverse]
  follow (S.exitT (decstack D (S2L l0 tp ws d0 <~ [] <~ TB TLone)) r)
  change (decstack D (S2L l0 tp ws d0 <~ TB TLone) <~ [1] <~ Rl D0 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ tblone]
  rfl

theorem s2_det (b : ℕ) (L : List dg) (d0 : dg) (L1 : List dg) (d1 : dg) (k : ℕ) (l0 r : side)
    (hI : IInc TLone L d0 L1 d1 (([1] : zF) ^ (3 * k))) (hIv : Inv L d0) (hb : b < k) :
    (RecT l0 TLone (U b 0 ++ L) d0 ([0, 0] +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ (3 * (b + 1))) <~ EXT <~
        (([1] : zF) ^ (3 * (k - (b + 1))))) TLone (List.replicate b Dm ++ L1) d1 r) := by
  obtain ⟨k', hk', _, _, hl⟩ :=
    iinc_liftg (ctxD b) (ctD b) (3 * k) hI (fun i _ => ctxD_ok b i) (Or.inr rfl) hIv
  rw [lpow1_length] at hk'
  have heq : k' = k := by omega
  subst k'
  have h0 := hl 0 (by omega)
  have hctx0 : ctxD b 0 = U b 0 := by unfold ctxD; simp
  have hctxk : ctxD b (0 + k) = List.replicate b Dm := by
    have hk : ¬ 0 + k ≤ b := by omega
    simp only [ctxD, hk, ↓reduceIte]
  rw [hctx0, hctxk, TR_D b k 0 (by omega) (by omega)] at h0
  follow (iinc_sound l0 r h0 (Or.inr (Or.inr rfl)))
  simp only [side_app, List.append_assoc]
  have h1 : 0 + k - (b + 1) = k - (b + 1) := by omega
  have h2 : b + 1 - 0 = b + 1 := by omega
  rw [h1, h2]

theorem s2_climb (F : ℕ) :
    ∀ (b : ℕ) (L : List dg) (d0 : dg) (l0 : side),
      2 * b + (if par d0 then 0 else 1) < F →
      Inv L d0 → d0 ≠ Dm → (∃ d, d ∈ L ∧ d ≠ D2) →
      ∃ T L' d' R,
        (∀ r : side, (RecT l0 TLone (U b 0 ++ L) d0 ((([0] : zF) ^ (2 * T)) +> r)) ==>*
          (RecT (l0 <~ (([1] : zF) ^ (3 * (b + 1))) <~ EXT <~ (([1] : zF) ^ R)) TLone L' d' r)) ∧
        Inv L' d' ∧ d' ≠ Dm ∧ L'.length = b + L.length ∧ T ≤ F ∧
        lv (L' ++ [d']) = lv (L ++ [d0]) + 3 * (T : ℤ) ∧
        3 * (b + 1) + R + cls (L' ++ [d']) = 7 * b + cls (L ++ [d0]) + 2 * T := by
  induction F with
  | zero => intro b L d0 l0 hF; omega
  | succ F ih =>
    intro b L d0 l0 hF hI hd0 hx
    have hdt : dtop TLone := Or.inr rfl
    have htp : topok TLone := Or.inr (Or.inr rfl)
    obtain ⟨L1, d1, N, hII, hI1, hd1, hl, hv, hc⟩ := iinc_exists L d0 hdt hI hd0 (fun _ => hx)
    obtain ⟨k, hk, hfast, hslow, hlift⟩ :=
      iinc_liftg (ctxW b) (fun _ => []) b hII (ctxW_ok TLone b) hdt hI
    rw [lpow1_length] at hk
    subst hk
    have hElv : lv (L1 ++ [d1]) = lv (L ++ [d0]) + 3 := by
      unfold lv; simp only [List.length_append, List.length_singleton, hl, hv]; ring
    by_cases hkb : k ≤ b
    · have hL := hlift 0 (by omega)
      unfold ctxW at hL
      simp only [Nat.sub_zero, Nat.zero_add, TR_nil] at hL
      have hx1 : ∃ d, d ∈ List.replicate k Dm ++ L1 ∧ d ≠ D2 := by
        cases k with
        | zero => rw [iinc_nil hII rfl]; simpa using hx
        | succ k => exact ⟨Dm, List.mem_cons_self, by decide⟩
      have hp := par_step hII hfast hslow hd0
      have hF1 : 2 * (b - k) + (if par d1 then 0 else 1) < F := by
        rcases hp with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
          { rw [e1] at hF; rw [e3]; simp only [Bool.false_eq_true, ite_true,
            ite_false] at hF ⊢; omega }
      obtain ⟨T, L', d', R, s1, hI', hd', hlL, hT, hlv, hcl⟩ :=
        ih (b - k) (List.replicate k Dm ++ L1) d1 (l0 <~
          (([1] : zF) ^ (3 * k))) hF1 (inv_dm k L1 d1 hI1) hd1 hx1
      rw [List.append_assoc, lv_dm] at hlv
      rw [List.append_assoc, cls_app (List.replicate k Dm), cls_dm] at hcl
      rw [List.length_append, List.length_replicate, hl] at hlL
      refine ⟨T + 1, L', d', R, fun r => ?_, hI', hd', by omega, by omega,
        by push_cast; omega, by omega⟩
      rw [lpow0_2]
      follow (iinc_sound l0 ((([0] : zF) ^ (2 * T)) +> r) hL htp)
      have hU : U (b - k) k ++ L1 = U (b - k) 0 ++ (List.replicate k Dm ++ L1) := by
        unfold U; simp [List.append_assoc]
      rw [hU]
      have hones : l0 <~ (([1] : zF) ^ (3 * (b + 1))) =
          l0 <~ (([1] : zF) ^ (3 * k)) <~ (([1] : zF) ^ (3 * (b - k + 1))) := by
        rw [ones_sides]; congr 2; omega
      rw [hones]
      exact s1 r
    · refine ⟨1, List.replicate b Dm ++ L1, d1, 3 * (k - (b + 1)), fun r => ?_,
        inv_dm b L1 d1 hI1, hd1, by simp [hl], by omega, ?_, ?_⟩
      · exact s2_det b L d0 L1 d1 k l0 r hII hI (by omega)
      · rw [List.append_assoc, lv_dm, hElv]; omega
      · rw [List.append_assoc, cls_app (List.replicate b Dm), cls_dm]; omega

omit S in
theorem pow4_bound (a : ℕ) : 2 * a + 8 ≤ 4 ^ (a + 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show a + 1 + 2 = (a + 2) + 1 by omega, Nat.pow_succ]
    omega

theorem s2_phase (N : ℕ) (l0 r : side) (hN : 2 ≤ N) :
    (RecT l0 TLone (List.replicate N D2) D1 ((([0] : zF) ^ (2 * 4 ^ N)) +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ (3 * N + 6)) <~ EXT <~
        (([1] : zF) ^ (2 * 4 ^ N - 3 * N - 8))) TLone (List.replicate (N - 1) D2) D1 r) := by
  rcases N with _ | _ | a
  · omega
  · omega
  · have hdt : dtop TLone := Or.inr rfl
    obtain ⟨T, L', d', R, s1, hI', hd', hl, hT, hlv, hcl⟩ :=
      s2_climb (2 * a + 3) a [Dm] D2 (l0 <~ (([1] : zF) ^ 9)) (by dsimp [par]; omega)
        inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by decide⟩
    dsimp only [List.length_singleton] at hl
    have hlv0 : lv ([Dm] ++ [D2]) = 10 := rfl
    have hcl0 : cls ([Dm] ++ [D2]) = 14 := rfl
    rw [hlv0] at hlv
    rw [hcl0] at hcl
    have hb := pow4_bound a
    set k := 4 ^ (a + 2) - 5 - T
    have hZ := p4nat (a + 2)
    have hk : 3 * (wv (L' ++ [d']) + (k : ℤ)) = 2 * (4 : ℤ) ^ (L'.length + 1) - 5 := by
      unfold lv at hlv
      rw [List.length_append, List.length_singleton, hl] at hlv
      rw [hl]
      change 3 * wv (L' ++ [d']) + (4 : ℤ) ^ (a + 2) = 10 + 3 * (T : ℤ) at hlv
      change 3 * (wv (L' ++ [d']) + (k : ℤ)) = 2 * (4 : ℤ) ^ (a + 2) - 5
      have hk_cast : (k : ℤ) = (4 : ℤ) ^ (a + 2) - 5 - (T : ℤ) := by
        rw [← hZ]; omega
      rw [hk_cast]
      omega
    obtain ⟨Nc, s2, hc2⟩ :=
      count_maxQ TLone [] hdt rfl k L' d' (l0 <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ (3 * (a + 1))) <~
        EXT <~ (([1] : zF) ^ R)) hI' hd' hk
    rw [hl] at s2 hc2
    have hmul : 2 * 4 ^ (a + 2) = 10 + 2 * T + 2 * k := by omega
    have hzeros : (([0] : zF) ^ (2 * 4 ^ (a + 2))) +> r =
        (([0] : zF) ^ 10) +> (([0] : zF) ^ (2 * T)) +> (([0] : zF) ^ (2 * k)) +> r := by
      rw [hmul, zeros_split, zeros_split]
    rw [hzeros]
    follow (climb_startQ TLone [] a l0 ((([0] : zF) ^ (2 * T)) +>
      ((([0] : zF) ^ (2 * k)) +> r)) hdt rfl)
    follow (s1 ((([0] : zF) ^ (2 * k)) +> r))
    follow (s2 r)
    rw [cls_app, cls_rep2] at hc2
    dsimp only [cls, cl, List.nil_append] at hc2
    have hones : l0 <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ (3 * (a + 1))) <~ EXT <~
      (([1] : zF) ^ R) <~ (([1] : zF) ^ Nc) =
        l0 <~ (([1] : zF) ^ (3 * (a + 2) + 6)) <~ EXT <~
          (([1] : zF) ^ (2 * 4 ^ (a + 2) - 3 * (a + 2) - 8)) := by
      rw [ones_sides l0, ones_sides]
      have h1 : 3 * (a + 1) + 9 = 3 * (a + 2) + 6 := by omega
      have h2 : Nc + R = 2 * 4 ^ (a + 2) - 3 * (a + 2) - 8 := by omega
      rw [h1, h2]
    dsimp only [List.nil_append]
    have hsub : a + 2 - 1 = a + 1 := rfl
    rw [hsub, hones]

theorem s2_last (l0 r : side) :
    (RecT l0 TLone [D2] D1 ((([0] : zF) ^ 12) +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 9) <~ EXT) TLone [] D3 r) := by
  follow (incs_sound 10 6 TLone [D2] D1 (EXT ++
    [1, 1, 1, 1, 1, 1, 1, 1, 1]) TLone [] D3 l0 r (by decide))
  rw [side_app]
  rfl

def KS : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, x => [x + 12]
  | N + 2, x => KS (N + 1) (2 * 4 ^ (N + 2) - 3 * (N + 2) - 8) ++ [x + 3 * (N + 2) + 9]

def Z2 : ℕ → ℕ
  | 0 => 0
  | 1 => 12
  | N + 2 => 2 * 4 ^ (N + 2) + Z2 (N + 1)

omit S in
theorem side1_eq (l : side) (a b : ℕ) (h : a = b) : l <~ (([1] : zF) ^ a) = l <~ (([1] : zF) ^ b) :=
    by
  subst h; rfl

omit S in
theorem S2T_app (ks ks' : List ℕ) (l : side) : S2T (ks ++ ks') l = S2T ks (S2T ks' l) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [S2T, ih]

theorem s2_run (N : ℕ) (hN : 1 ≤ N) :
    ∀ (l : side) (x : ℕ) (r : side),
      (RecT (l <~ [1, 1] <~
        (([1] : zF) ^ x)) TLone (List.replicate N D2) D1 ((([0] : zF) ^ (Z2 N)) +> r)) ==>*
        (RecT (S2T (KS N x) l <~ [1, 1]) TLone [] D3 r) := by
  induction N with
  | zero => omega
  | succ N ih =>
    intro l x r
    cases N with
    | zero =>
      dsimp only [KS, Z2, List.replicate]
      follow (s2_last (l <~ [1, 1] <~ (([1] : zF) ^ x)) r)
      dsimp only [S2T]
      have hones : l <~ [1, 1] <~ (([1] : zF) ^ x) <~ (([1] : zF) ^ 9) <~ EXT =
          l <~ (([1] : zF) ^ (x + 12 + 2)) <~ [0, 1, 1, 0] <~ [1, 1] := by
        change l <~ (([1] : zF) ^ 2) <~ (([1] : zF) ^ x) <~ (([1] : zF) ^ 9) <~
          (([1, 1] : zF) ++ [0, 1, 1, 0] ++ ([1] : zF) ^ 3) =
          l <~ (([1] : zF) ^ (x + 12 + 2)) <~ [0, 1, 1, 0] <~ [1, 1]
        rw [← side_app, ← side_app, ones_sides, ones_sides, ones_sides]
        congr 2
        exact side1_eq l _ _ (by omega)
      rw [hones]
    | succ N =>
      change (RecT (l <~ [1, 1] <~ (([1] : zF) ^ x)) TLone (List.replicate (N + 2) D2) D1
        ((([0] : zF) ^ (2 * 4 ^ (N + 2) + Z2 (N + 1))) +> r)) ==>* _
      rw [zeros_split]
      follow (s2_phase (N + 2) (l <~ [1, 1] <~ (([1] : zF) ^ x)) ((([0] : zF) ^ (Z2 (N + 1))) +>
        r) (by omega))
      have hsub : N + 2 - 1 = N + 1 := rfl
      rw [hsub]
      have hones : l <~ [1, 1] <~ (([1] : zF) ^ x) <~ (([1] : zF) ^ (3 * (N + 2) + 6)) <~ EXT =
          S2T [x + 3 * (N + 2) + 9] l <~ [1, 1] := by
        dsimp only [S2T]
        change l <~ (([1] : zF) ^ 2) <~ (([1] : zF) ^ x) <~ (([1] : zF) ^ (3 * (N + 2) + 6)) <~
          (([1, 1] : zF) ++ [0, 1, 1, 0] ++ ([1] : zF) ^ 3) =
          l <~ (([1] : zF) ^ (x + 3 * (N + 2) + 9 + 2)) <~ [0, 1, 1, 0] <~ [1, 1]
        rw [← side_app, ← side_app, ones_sides, ones_sides, ones_sides]
        congr 2
        exact side1_eq l _ _ (by omega)
      rw [hones]
      follow
        (ih (by omega) (S2T [x + 3 * (N + 2) + 9] l) (2 * 4 ^ (N + 2) - 3 * (N + 2) - 8) r)
      change
        (RecT (S2T (KS (N + 1) (2 * 4 ^ (N + 2) - 3 * (N + 2) - 8)) (S2T [x + 3 * (N + 2) + 9] l) <~
          [1, 1]) TLone [] D3 r) ==>*
        (RecT (S2T (KS (N + 1) (2 * 4 ^ (N + 2) - 3 * (N + 2) - 8) ++ [x + 3 * (N + 2) + 9]) l <~
          [1, 1]) TLone [] D3 r)
      rw [S2T_app]

omit S in
theorem ctl : topok TLone := Or.inr (Or.inr rfl)

theorem rcopy (ds : List dg) (W R : side) (hn : ds ≠ []) (h3 : count3 ds = 0) :
    (W <~ TB TLone ⟪C⟫> [1, 1] +> Ercat ds.reverse +> R) ==>*
      (decstack ds (W <~ TB TLone) ⟪C⟫> [1, 1] +> R) := by
  rw [dec_inputB ds R hn]
  have h := rpass W ([1, 1] +> R) (rp_copy TLone ds h3 [])
  simpa [List.append_nil, List.reverse_reverse, decstack] using h

omit S in
theorem Ercat_snoc (ds : List dg) (d : dg) :
    Ercat (ds ++ [d]).reverse = Ercat ds.reverse ++ Er' d := by
  rw [List.reverse_append]; rfl

theorem restart (W' : List dg) (l0 r : side) (h3 : count3 W' = 0) :
    (lstack (W' ++ [Dm]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~
      [1, 1, 1] ⟪S.SA⟫> (([0] : zF) ^ 10) +> r) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 9)) TLone (W' ++ [D2]) D2 r) := by
  change (lstack (W' ++ [Dm]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~ [1, 1, 1] ⟪S.SA⟫>
    [0, 0, 0, 0, 0, 0, 0, 0] +> ([0, 0] +> r)) ==>* _
  follow (S.rs_open (lstack (W' ++ [Dm]).reverse (base TLone l0)) ([0, 0] +> r))
  follow (S.low9 (lstack (W' ++ [Dm]).reverse (base TLone l0)) r)
  change (lstack (W' ++ [Dm]).reverse (base TLone l0) ⟪S.SA⟫>
    [0, 0, 0, 0] +> ([0, 0, 0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)) ==>* _
  follow (erases (W' ++ [Dm]).reverse (base TLone l0) ([0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB TLone l0 (Ercat (W' ++ [Dm]).reverse +> [0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  have h3m : count3 (W' ++ [Dm]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W' ++ [Dm]) (l0 <~ [1, 1, 1]) ([0, 0, 0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +>
    r) (app_cons_nn W' Dm []) h3m)
  rw [decstack_app]
  follow (S.trig_mg (decstack W' (l0 <~ [1, 1, 1] <~ TB TLone)) ([0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back TLone W' (l0 <~ [1, 1, 1]) D0 ([0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  rw [← Str_app_assoc (Ercat W'.reverse) (Er' D0), ← Ercat_snoc]
  have h30 : count3 (W' ++ [D0]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1]) ([0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) (app_cons_nn W' D0 []) h30)
  rw [decstack_app]
  follow (S.e2_0 (decstack W' (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone)) ([0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back TLone W' (l0 <~ [1, 1, 1] <~ [1, 1, 1]) D2 ([0] +> [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  rw [← Str_app_assoc (Ercat W'.reverse) (Er' D2), ← Ercat_snoc]
  have h32 : count3 (W' ++ [D2]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W' ++ [D2]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1]) ([0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) (app_cons_nn W' D2 []) h32)
  follow
    (S.lowexit1 (decstack (W' ++ [D2]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone)) r)
  change (decstack (W' ++ [D2]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone) <~ [1] <~
    Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ (topok_tb _ ctl)]
  unfold RecT
  dsimp only [lstack]
  rfl

omit S in
theorem dtl : dtop TLone := Or.inr rfl

theorem count_lowQ (Q : List dg) (hQ : count3 Q = 0)
    (k : ℕ) (ws : List dg) (d0 : dg) (c : List dg) (y : dg) (l0 r : side)
    (hI : Inv ws d0) (hd0 : d0 ≠ Dm) (hy : y ≠ Dm)
    (hc : ∀ x ∈ c, pos012 x) (hlc : c.length ≤ ws.length)
    (hlv : lv (c ++ [y]) = lv (ws ++ [d0]) + 3 * (k : ℤ))
    (hb : 3 * (wv (ws ++ [d0]) + (k : ℤ)) < 2 * ((4 : ℤ) ^ (ws.length + 1) - 1)) :
    ∃ N,
      ((RecT l0 TLone (Q ++ ws) d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ N)) TLone (Q ++ List.replicate (ws.length - c.length) Dm ++
          c) y r)) ∧
      N + cls ((List.replicate (ws.length - c.length) Dm ++ c) ++ [y]) = cls (ws ++ [d0]) + 2 * k :=
        by
  obtain ⟨ws', d0', N, hs, hI', hd', hl, hw, hcl, _⟩ := incKQ TLone Q dtl hQ k ws d0 l0 r hI hd0 hb
  obtain ⟨e1, e2⟩ := low_unique ws' d0' c y hI' hd' hy hc (by omega)
    (by unfold lv at hlv ⊢; simp only [List.length_append, List.length_singleton, hw,
      hl] at hlv ⊢; omega)
  subst e2
  rw [hl] at e1
  rw [e1, ← List.append_assoc] at hs
  rw [e1] at hcl
  exact ⟨N, hs, hcl⟩

theorem s3_climb (Q0 : List dg) (x : dg) (F : ℕ) (hQ : count3 Q0 = 0) (hx : tgt x) :
    ∀ (b : ℕ) (L : List dg) (d0 : dg) (l0 : side),
      2 * b + (if par d0 then 0 else 1) < F →
      Inv L d0 → d0 ≠ Dm → (∃ d, d ∈ L ∧ d ≠ D2) →
      ∃ T L' d' R,
        (∀ r : side, (RecT l0 TLone (Q0 ++ [x] ++ U b 0 ++ L) d0 ((([0] : zF) ^ (2 * T)) +> r)) ==>*
          (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q0 ++ [sc x] ++ L') d' r)) ∧
        Inv L' d' ∧ d' ≠ Dm ∧ L'.length = (b + 1) + L.length ∧ T ≤ F ∧
        lv (L' ++ [d']) = lv (L ++ [d0]) + 3 * (T : ℤ) ∧
        R + cls (L' ++ [d']) + cl (sc x) = cl x + 7 * b + 9 + cls (L ++ [d0]) + 2 * T := by
  induction F with
  | zero => intro b L d0 l0 hF; omega
  | succ F ih =>
    intro b L d0 l0 hF hI hd0 hxl
    obtain ⟨L1, d1, N, hII, hI1, hd1, hl, hv, hc⟩ := iinc_exists L d0 dtl hI hd0 (fun _ => hxl)
    obtain ⟨k, hk, hfast, hslow, hL⟩ :=
      iinc_liftg (ctxF Q0 x b) (ctF x b) N hII (fun i _ => ctxF_ok TLone Q0 x b i ctl hQ hx) dtl hI
    rw [lpow1_length] at hk
    subst hk
    have hL0 := hL 0 (by omega)
    have hctx0 : ctxF Q0 x b 0 = Q0 ++ [x] ++ U b 0 := by unfold ctxF; simp
    rw [hctx0, Nat.zero_add] at hL0
    have hElv : lv (L1 ++ [d1]) = lv (L ++ [d0]) + 3 := by
      unfold lv; simp only [List.length_append, List.length_singleton, hl, hv]; ring
    by_cases hkb : k ≤ b
    · have hctxk : ctxF Q0 x b k = Q0 ++ [x] ++ U (b - k) k := by
        unfold ctxF; simp only [hkb, ↓reduceIte]
      rw [TR_F0 x b k 0 (by omega), hctxk] at hL0
      have hx1 : ∃ d, d ∈ List.replicate k Dm ++ L1 ∧ d ≠ D2 := by
        cases k with
        | zero => rw [iinc_nil hII rfl]; simpa using hxl
        | succ k => exact ⟨Dm, List.mem_cons_self, by decide⟩
      have hp := par_step hII hfast hslow hd0
      have hF1 : 2 * (b - k) + (if par d1 then 0 else 1) < F := by
        rcases hp with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
          { rw [e1] at hF; rw [e3]; simp only [Bool.false_eq_true, ite_true,
            ite_false] at hF ⊢; omega }
      obtain ⟨T, L', d', R, s1, hI', hd', hlL, hT, hlv, hcl⟩ :=
        ih (b - k) (List.replicate k Dm ++ L1) d1 (l0 <~
          (([1] : zF) ^ (3 * k))) hF1 (inv_dm k L1 d1 hI1) hd1 hx1
      rw [List.append_assoc, lv_dm] at hlv
      rw [List.append_assoc, cls_app (List.replicate k Dm), cls_dm] at hcl
      rw [List.length_append, List.length_replicate, hl] at hlL
      refine ⟨T + 1, L', d', R + 3 * k, fun r => ?_, hI', hd', by omega, by omega,
        by push_cast; omega, by omega⟩
      rw [lpow0_2]
      follow (iinc_sound l0 ((([0] : zF) ^ (2 * T)) +> r) hL0 ctl)
      have hU : Q0 ++ [x] ++ U (b - k) k ++ L1 =
        Q0 ++ [x] ++ U (b - k) 0 ++ (List.replicate k Dm ++ L1) := by
        unfold U; simp [List.append_assoc]
      rw [hU]
      follow (s1 r)
      rw [ones_sides]
    · have hctxk : ctxF Q0 x b k = Q0 ++ [sc x] ++ List.replicate (b + 1) Dm := by
        unfold ctxF; simp only [hkb, ↓reduceIte]
      rw [TR_F x b k 0 (by omega) (by omega), hctxk] at hL0
      refine ⟨1, List.replicate (b + 1) Dm ++ L1, d1, 3 * k + nt x, fun r => ?_,
        inv_dm (b + 1) L1 d1 hI1, hd1, by simp [hl], by omega, ?_, ?_⟩
      · have hassoc : (Q0 ++ [sc x] ++ List.replicate (b + 1) Dm) ++ L1 =
            Q0 ++ [sc x] ++ (List.replicate (b + 1) Dm ++ L1) := by simp [List.append_assoc]
        rw [← hassoc]
        exact iinc_sound l0 r hL0 ctl
      · rw [List.append_assoc, lv_dm, hElv]; omega
      · rw [List.append_assoc, cls_app (List.replicate (b + 1) Dm), cls_dm]
        rcases hx with rfl | rfl | rfl <;> dsimp [sc, cl, nt] <;> omega

theorem cycle (Q0 : List dg) (x : dg) (a : ℕ) (l0 : side) (hQ : count3 Q0 = 0) (hx : tgt x) :
    ∃ T L' d' R,
      (∀ r : side,
        (RecT l0 TLone (Q0 ++ [x] ++ List.replicate (a + 2) D2) D1 ((([0] : zF) ^ (10 + 2 * T)) +>
          r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q0 ++ [sc x] ++ L') d' r)) ∧
      Inv L' d' ∧ d' ≠ Dm ∧ L'.length = a + 2 ∧ T ≤ 2 * a + 3 ∧
      lv (L' ++ [d']) = 10 + 3 * (T : ℤ) ∧
      R + cls (L' ++ [d']) + cl (sc x) = cl x + 7 * a + 32 + 2 * T := by
  obtain ⟨T, L', d', R, s1, hI', hd', hl, hT, hlv, hcl⟩ :=
    s3_climb Q0 x (2 * a + 3) hQ hx a [Dm] D2 (l0 <~ (([1] : zF) ^ 9))
      (by dsimp [par]; omega) inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by decide⟩
  dsimp only [List.length_singleton] at hl
  have hlv0 : lv ([Dm] ++ [D2]) = 10 := rfl
  have hcl0 : cls ([Dm] ++ [D2]) = 14 := rfl
  rw [hlv0] at hlv
  rw [hcl0] at hcl
  refine ⟨T, L', d', R + 9, fun r => ?_, hI', hd', hl, hT, hlv, by omega⟩
  rw [zeros_split]
  have hQx : count3 (Q0 ++ [x]) = 0 := by rw [count3_app, hQ, count3_one x (tgt_ne3 x hx)]
  follow (climb_startQ TLone (Q0 ++ [x]) a l0 ((([0] : zF) ^ (2 * T)) +> r) dtl hQx)
  have hassoc : (Q0 ++ [x]) ++ U a 0 ++ [Dm] = Q0 ++ [x] ++ U a 0 ++ [Dm] := rfl
  follow (s1 r)
  rw [ones_sides]

theorem mround (REP : List dg) (L : side) (Y : zF) (r : side) (hn : REP ≠ []) (h3 : count3 REP = 0)
:
    (lstack REP.reverse (base (TDig D2) L) ⟪S.SA⟫> [0, 0, 0, 0] +> Y +> r) ==>*
      (decstack REP (L <~ [1, 1, 1] <~ TB (TDig D2)) ⟪C⟫> [1, 1] +> Y +> r) := by
  follow (erases REP.reverse (base (TDig D2) L) (Y +> r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB (TDig D2) L (Ercat REP.reverse +> Y +> r) (Or.inr (Or.inl rfl)))
  rw [dec_inputB REP (Y +> r) hn]
  have hc := rp_copy (TDig D2) REP h3 []
  rw [List.append_nil] at hc
  follow (rpass (L <~ [1, 1, 1]) ([1, 1] +> Y +> r) hc)
  rw [List.reverse_reverse]
  rfl

theorem mrounds (Ys : List zF) :
    ∀ (Y : zF) (L : side) (REP : List dg) (r : side),
      REP ≠ [] → count3 REP = 0 → mchain S.tm S.SA S.MREC Y Ys →
      (lstack REP.reverse (base (TDig D2) L) ⟪S.SA⟫> [0, 0, 0, 0] +> Y +> r) ==>*
        (decstack REP (L <~ (([1] : zF) ^ (3 * (Ys.length + 1))) <~ TB (TDig D2)) <~
          S.MREC ⟪C⟫> r) := by
  induction Ys with
  | nil =>
    intro Y L REP r hn h3 h
    follow (mround REP L Y r hn h3)
    exact h _ _
  | cons Y' Ys ih =>
    intro Y L REP r hn h3 ⟨h1, h2⟩
    follow (mround REP L Y r hn h3)
    follow (h1 _ _)
    rw [dec_l, TB_base (TDig D2) _ (Or.inr (Or.inl rfl))]
    follow (ih Y' (L <~ [1, 1, 1]) REP r hn h3 h2)
    dsimp only [List.length_cons]
    have hmul : 3 * (Ys.length + 1 + 1) = 3 * (Ys.length + 1) + 3 := by omega
    rw [hmul, lpow_add, Str_app_assoc]
    rfl

theorem merge (REP W1 : List dg) (l0 r : side)
    (hn : REP ≠ []) (h3 : count3 REP = 0) (ht : toks (D2 :: REP) = 3 :: (toks W1 ++ [2])) :
    (RecT l0 TLone (W1 ++ [Dm, Dm, D3, Dm, D3, D0]) D0 (S.EXT1 +> (([0] : zF) ^ S.MZ) +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ S.MR)) (TDig D2) (REP ++ S.MT) S.ML r) := by
  unfold RecT
  rw [lone_merge REP W1 l0 ht]
  follow (S.mg0 (lstack REP.reverse (base (TDig D2) l0)) r)
  follow (mrounds S.MYs S.MY0 l0 REP r hn h3 S.mgc)
  rw [rec_out REP (l0 <~ (([1] : zF) ^ S.MR)) S.MT S.ML S.MREC S.mrec]

omit S in
theorem count3_snoc (Q : List dg) (d : dg) (hQ : count3 Q = 0) (hd : d ≠ D3) :
    count3 (Q ++ [d]) = 0 := by
  rw [count3_app, hQ, count3_one d hd]

def Run (l0 : side) (tp : top) (W : List dg) (d : dg) (T : side) (W' : List dg) (d' : dg)
    (T' : side) (K : ℕ) : Prop :=
  ∃ Rx, ((RecT l0 tp W d T) ==>* (RecT (l0 <~ (([1] : zF) ^ Rx)) tp W' d' T')) ∧
    Rx + cls (W' ++ [d']) = cls (W ++ [d]) + K

macro "cz_all" : tactic =>
  `(tactic| simp only [cls_app, cls_rep2, cls_dm, cls_U, cls_zm, cls, cl, sc, List.cons_append,
    List.nil_append] at *)

theorem pa_step (Q B : List dg) (d : dg) (k : ℕ) (l0 r : side)
    (hQ : count3 Q = 0) (hI : Inv B d) (hd : d ≠ Dm) (hl : 3 ≤ B.length)
    (hv : lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ B.length)
    (hm : 6 * (B.length : ℤ) + 1 ≤ lv (B ++ [d]) + 3 * (k : ℤ) - 3 * (4 : ℤ) ^ B.length)
    (ht : lv (B ++ [d]) + 3 * (k : ℤ) - 3 * (4 : ℤ) ^ B.length + 5 ≤ 3 * (4 : ℤ) ^ (B.length - 1)) :
    ∃ B' d' R,
      ((RecT l0 TLone (Q ++ B) d ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q ++ [D0, Dm] ++ B') d' r)) ∧
      Inv B' d' ∧ d' ≠ Dm ∧ B'.length = B.length - 2 ∧
      lv (B' ++ [d']) = lv (B ++ [d]) + 3 * (k : ℤ) - 3 * (4 : ℤ) ^ B.length ∧
      R + cls ((Q ++ [D0, Dm] ++ B') ++ [d']) = cls ((Q ++ B) ++ [d]) + 2 * k := by
  have hBne : B ≠ [] := by intro h; subst h; simp at hl
  obtain ⟨B0, rfl, hI1⟩ := force_m B d hI hBne hv
  dsimp only [List.length_cons] at hl hv hm ht ⊢
  have hsub1 : B0.length + 1 - 1 = B0.length := by omega
  rw [hsub1] at ht
  have hdm : (Dm :: B0) ++ [d] = List.replicate 1 Dm ++ (B0 ++ [d]) := rfl
  rw [hdm, lv_dm] at hv hm ht ⊢
  have EL := lv_snoc_len B0 d
  have P0 := pow4_ge1 B0.length
  have P1 := pow4_S B0.length
  obtain ⟨k1, hk1⟩ := count_to_top B0 d (by omega)
  have hQm : count3 (Q ++ [Dm]) = 0 := count3_snoc Q Dm hQ (by decide)
  obtain ⟨N1, S1, C1⟩ := count_maxQ TLone (Q ++ [Dm]) dtl hQm k1 B0 d l0 hI1 hd hk1
  obtain ⟨T, L', d', R2, S2, hI2, hd2, hl2, hT, hlv2, C2⟩ :=
    cycle Q Dm (B0.length - 2) (l0 <~ (([1] : zF) ^ N1)) hQ (Or.inl rfl)
  have hlenB0 : B0.length - 2 + 2 = B0.length := by omega
  rw [hlenB0] at S2 hl2
  dsimp only [sc] at S2
  set k3 := k - k1 - 5 - T
  have hk3 : (k3 : ℤ) = (k : ℤ) - (k1 : ℤ) - 5 - (T : ℤ) := by omega
  have hQ0 : count3 (Q ++ [D0]) = 0 := count3_snoc Q D0 hQ (by decide)
  have EL2 := lv_snoc_len L' d'
  rw [hl2] at EL2
  obtain ⟨ws', d0', N3, S3, hI3, hd3, hl3, hw3, C3, _⟩ :=
    incKQ TLone (Q ++ [D0]) dtl hQ0 k3 L' d' (l0 <~ (([1] : zF) ^ N1) <~
      (([1] : zF) ^ R2)) r hI2 hd2 (by rw [hl2]; omega)
  have EL3 := lv_snoc_len ws' d0'
  rw [hl3, hl2] at EL3
  have hwsne : ws' ≠ [] := by intro h; subst h; simp at hl3; omega
  obtain ⟨B', rfl, hI4⟩ := force_m ws' d0' hI3 hwsne (by rw [hl3, hl2]; omega)
  refine ⟨B', d0', N3 + R2 + N1, ?_, hI4, hd3, ?_, ?_, ?_⟩
  · have hmul : 2 * k = 2 * k1 + ((10 + 2 * T) + 2 * k3) := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (2 * k1)) +> (([0] : zF) ^ (10 + 2 * T)) +> (([0] : zF) ^ (2 * k3)) +> r := by
      rw [hmul, zeros_split, zeros_split]
    rw [hzeros]
    have hQdm : Q ++ Dm :: B0 = (Q ++ [Dm]) ++ B0 := by simp [List.append_assoc]
    rw [hQdm]
    follow (S1 ((([0] : zF) ^ (10 + 2 * T)) +> ((([0] : zF) ^ (2 * k3)) +> r)))
    follow (S2 ((([0] : zF) ^ (2 * k3)) +> r))
    follow S3
    rw [ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · dsimp only [List.length_cons] at hl3 ⊢; omega
  · have E4 : lv ((Dm :: B') ++ [d0']) = lv (B' ++ [d0']) := lv_dm 1 (B' ++ [d0'])
    omega
  · cz_all; omega

theorem xstep (Q : List dg) (x : dg) (B : List dg) (d : dg) (c : List dg) (y : dg) (k : ℕ) (l0 r :
side)
    (hQ : count3 Q = 0) (hx : tgt x) (hI : Inv B d) (hd : d ≠ Dm) (hl : 2 ≤ B.length)
    (hc : ∀ z ∈ c, pos012 z) (hy : y ≠ Dm) (hlc : c.length ≤ B.length)
    (hv : lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ (B.length + 1))
    (hval : lv (c ++ [y]) = lv (B ++ [d]) + 3 * (k : ℤ) - 3 * (4 : ℤ) ^ (B.length + 1))
    (hm : 6 * (B.length : ℤ) + 7 ≤ lv (c ++ [y]))
    (ht : lv (c ++ [y]) + 3 ≤ 3 * (4 : ℤ) ^ (B.length + 1)) :
    Run l0 TLone (Q ++ [x] ++ B) d ((([0] : zF) ^ (2 * k)) +> r)
      (Q ++ [sc x] ++ List.replicate (B.length - c.length) Dm ++ c) y r (2 * k) := by
  have EL := lv_snoc_len B d
  have P0 := pow4_ge1 B.length
  have P1 := pow4_S B.length
  obtain ⟨k1, hk1⟩ := count_to_top B d (by omega)
  have hQx : count3 (Q ++ [x]) = 0 := count3_snoc Q x hQ (tgt_ne3 x hx)
  obtain ⟨N1, S1, C1⟩ := count_maxQ TLone (Q ++ [x]) dtl hQx k1 B d l0 hI hd hk1
  obtain ⟨T, L', d', R2, S2, hI2, hd2, hl2, hT, hlv2, C2⟩ :=
    cycle Q x (B.length - 2) (l0 <~ (([1] : zF) ^ N1)) hQ hx
  have hlenB : B.length - 2 + 2 = B.length := by omega
  rw [hlenB] at S2 hl2
  set k3 := k - k1 - 5 - T
  have hk3 : (k3 : ℤ) = (k : ℤ) - (k1 : ℤ) - 5 - (T : ℤ) := by omega
  have hQs : count3 (Q ++ [sc x]) = 0 := count3_snoc Q (sc x) hQ (sc_ne3 x hx)
  have EL2 := lv_snoc_len L' d'
  rw [hl2] at EL2
  obtain ⟨N3, S3, C3⟩ :=
    count_lowQ (Q ++ [sc x]) hQs k3 L' d' c y (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ R2)) r
    hI2 hd2 hy hc (by omega) (by omega) (by rw [hl2]; omega)
  refine ⟨N3 + R2 + N1, ?_, ?_⟩
  · have hmul : 2 * k = 2 * k1 + ((10 + 2 * T) + 2 * k3) := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (2 * k1)) +> (([0] : zF) ^ (10 + 2 * T)) +> (([0] : zF) ^ (2 * k3)) +> r := by
      rw [hmul, zeros_split, zeros_split]
    rw [hzeros]
    follow (S1 ((([0] : zF) ^ (10 + 2 * T)) +> ((([0] : zF) ^ (2 * k3)) +> r)))
    follow (S2 ((([0] : zF) ^ (2 * k3)) +> r))
    follow S3
    rw [ones_sides, ones_sides, hl2]
  · rw [hl2] at C3
    cz_all; omega

def pz : dg → dg
  | D0 => Dm
  | D1 => D0
  | D2 => D1
  | d => d

omit S in
theorem lv_pos_bound (C : List dg) (y : dg) (hC : ∀ x ∈ C, pos012 x) (hy : dv y ≤ 3) :
    lv (C ++ [y]) ≤ 3 * (4 : ℤ) ^ (C.length + 1) + 1 := by
  rw [lv_snoc_len, wv_snoc]
  obtain ⟨_, hw⟩ := wv_pos012 C hC
  rw [pow_succ]
  omega

omit S in
theorem dv_le3 (d : dg) : dv d ≤ 3 := by cases d <;> decide

theorem pat_step (Q A : List dg) (z : dg) (e : ℕ) (C : List dg) (y : dg) (k : ℕ) (l0 r : side)
    (hQ : count3 (Q ++ A) = 0) (hz : z = D0 ∨ z = D1 ∨ z = D2)
    (hC : ∀ x ∈ C, pos012 x) (hy : y ≠ Dm) (he : 1 ≤ e) (hl : 2 ≤ e + C.length)
    (hk : 3 * (k : ℤ) = lv (C ++ [y]) + 5) (hm : 6 * ((e + C.length : ℕ) : ℤ) + 7 ≤ lv (C ++ [y])) :
    Run l0 TLone (Q ++ A ++ [pz z] ++
      List.replicate (e + C.length) D2) D1 ((([0] : zF) ^ (2 * k)) +> r)
      (Q ++ A ++ [z] ++ List.replicate e Dm ++ C) y r (2 * k) := by
  have hx : tgt (pz z) := by
    rcases hz with rfl | rfl | rfl <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have hs : sc (pz z) = z := by rcases hz with rfl | rfl | rfl <;> rfl
  obtain ⟨T, L', d', R2, S2, hI2, hd2, hl2, hT, hlv2, C2⟩ :=
    cycle (Q ++ A) (pz z) (e + C.length - 2) l0 hQ hx
  have hlen : e + C.length - 2 + 2 = e + C.length := by omega
  rw [hlen] at S2 hl2
  rw [hs] at S2 C2
  set k3 := k - 5 - T
  have hk3 : (k3 : ℤ) = (k : ℤ) - 5 - (T : ℤ) := by omega
  have hzn3 : z ≠ D3 := by rcases hz with rfl | rfl | rfl <;> decide
  have hQz : count3 ((Q ++ A) ++ [z]) = 0 := count3_snoc (Q ++ A) z hQ hzn3
  have EL2 := lv_snoc_len L' d'
  rw [hl2] at EL2
  have hB := lv_pos_bound C y hC (dv_le3 y)
  have hP : 4 * (4 : ℤ) ^ (C.length + 1) ≤ (4 : ℤ) ^ (e + C.length + 1) := by
    have heq : 4 * (4 : ℤ) ^ (C.length + 1) = (4 : ℤ) ^ (C.length + 2) := by rw [pow_succ]; ring
    rw [heq]
    exact pow4_mono (C.length + 2) (e + C.length + 1) (by omega)
  obtain ⟨N3, S3, C3⟩ := count_lowQ ((Q ++ A) ++ [z]) hQz k3 L' d' C y (l0 <~ (([1] : zF) ^ R2)) r
    hI2 hd2 hy hC (by omega) (by omega) (by rw [hl2]; push_cast at hm ⊢; omega)
  refine ⟨N3 + R2, ?_, ?_⟩
  · have hmul : 2 * k = (10 + 2 * T) + 2 * k3 := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (10 + 2 * T)) +> (([0] : zF) ^ (2 * k3)) +> r := by
      rw [hmul, zeros_split]
    rw [hzeros]
    follow (S2 ((([0] : zF) ^ (2 * k3)) +> r))
    follow S3
    have hsub : e + C.length - C.length = e := by omega
    rw [ones_sides, hl2, hsub]
  · rw [hl2] at C3
    have hsub : e + C.length - C.length = e := by omega
    rw [hsub] at C3
    cz_all; omega

omit S in
theorem ones3_eq (l : side) : l <~ [1, 1, 1] = l <~ (([1] : zF) ^ 3) := rfl

theorem wave_fire (Q : List dg) (x : dg) (a : ℕ) (l0 : side) (hQ : count3 Q = 0) (hx : tgt x) :
    ∃ T L' d' R,
      (∀ r : side,
        (RecT l0 TLone (Q ++ [x] ++ U (a + 1) 0) D0 ((([0] : zF) ^ (4 + 2 * T)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q ++ [sc x] ++ L') d' r)) ∧
      Inv L' d' ∧ d' ≠ Dm ∧ L'.length = a + 2 ∧ T ≤ 2 * a + 2 ∧
      lv (L' ++ [d']) = 10 + 3 * (T : ℤ) ∧
      R + cls ((Q ++ [sc x] ++ L') ++ [d']) =
        cls ((Q ++ [x] ++ U (a + 1) 0) ++ [D0]) + (4 + 2 * T) := by
  have hQx : count3 (Q ++ [x]) = 0 := count3_snoc Q x hQ (tgt_ne3 x hx)
  have I1 : IInc TLone (Q ++ [x] ++ U (a + 1) 0) D0 (Q ++ [x] ++ U (a + 1) 0) D1 [] :=
    IInc.II_fast _ D0 (Or.inl rfl)
  have hR : RP TLone [] (Q ++ [x] ++ U (a + 1) 0) [] TLone (Q ++ [x] ++ U a 1).reverse := by
    apply rp_pre TLone (Q ++ [x]) hQx
    rw [List.append_nil]
    have hrev : (Q ++ [x] ++ U a 1).reverse = (U a 1).reverse ++ (Q ++ [x]).reverse := by
      simp [List.reverse_append, List.append_assoc]
    rw [hrev]
    exact rp_waveR TLone (Q ++ [x]).reverse a 0
  have I2 : IInc TLone (Q ++ [x] ++ U (a + 1) 0) D1 (Q ++ [x] ++ U a 1) D2 [1, 1, 1] := by
    have hnn : Q ++ [x] ++ U (a + 1) 0 ≠ [] := by rw [List.append_assoc]; exact app_cons_nn Q x _
    have h := II_low1' TLone (Q ++ [x] ++ U (a + 1) 0) [] (Q ++ [x] ++ U a 1).reverse hnn hR
    simpa [List.reverse_reverse] using h
  obtain ⟨T, L', d', R1, S1, hI', hd', hl, hT, hlv, C1⟩ :=
    s3_climb Q x (2 * a + 2) hQ hx a [Dm] D2 (l0 <~ [1, 1, 1]) (by dsimp [par]; omega)
      inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by decide⟩
  dsimp only [List.length_singleton] at hl
  have hlv0 : lv ([Dm] ++ [D2]) = 10 := rfl
  rw [hlv0] at hlv
  refine ⟨T, L', d', R1 + 3, fun r => ?_, hI', hd', hl, hT, hlv, ?_⟩
  · rw [zeros_split 4 (2 * T)]
    change (RecT l0 TLone (Q ++ [x] ++ U (a + 1) 0) D0 ([0, 0] +> [0, 0] +>
      ((([0] : zF) ^ (2 * T)) +> r))) ==>* _
    refine iinc_step l0 _ I1 ctl ?_
    refine iinc_step _ _ I2 ctl ?_
    have hU : Q ++ [x] ++ U a 1 = Q ++ [x] ++ U a 0 ++ [Dm] := by unfold U; simp [List.append_assoc]
    rw [hU]
    follow (S1 r)
    rw [ones3_eq, ones_sides]
  · cz_all; omega

theorem k3_low (Q : List dg) (x : dg) (a : ℕ) (c : List dg) (y : dg) (e k : ℕ) (l0 r : side)
    (hQ : count3 Q = 0) (hx : tgt x) (hc : ∀ z ∈ c, pos012 z) (hy : y ≠ Dm)
    (hl : e + c.length = a + 2) (hk : 3 * (k : ℤ) = lv (c ++ [y]) - 4)
    (hm : 6 * (a : ℤ) + 16 ≤ lv (c ++ [y])) (ht : lv (c ++ [y]) + 3 ≤ 3 * (4 : ℤ) ^ (a + 3)) :
    Run l0 TLone (Q ++ [x] ++ U (a + 1) 0) D0 ((([0] : zF) ^ (2 * k)) +> r)
      (Q ++ [sc x] ++ List.replicate e Dm ++ c) y r (2 * k) := by
  obtain ⟨T, L', d', R1, S1, hI', hd', hlL, hT, hlv, C1⟩ := wave_fire Q x a l0 hQ hx
  set k3 := k - 2 - T
  have hk3 : (k3 : ℤ) = (k : ℤ) - 2 - (T : ℤ) := by omega
  have hQs : count3 (Q ++ [sc x]) = 0 := count3_snoc Q (sc x) hQ (sc_ne3 x hx)
  have EL := lv_snoc_len L' d'
  rw [hlL] at EL
  change lv (L' ++ [d']) = 3 * wv (L' ++ [d']) + (4 : ℤ) ^ (a + 3) at EL
  obtain ⟨N3, S3, C3⟩ := count_lowQ (Q ++ [sc x]) hQs k3 L' d' c y (l0 <~ (([1] : zF) ^ R1)) r
    hI' hd' hy hc (by omega) (by omega)
    (by rw [hlL]; change 3 * (wv (L' ++ [d']) + (k3 : ℤ)) < 2 * ((4 : ℤ) ^ (a + 3) - 1); omega)
  have hsub : a + 2 - c.length = e := by omega
  refine ⟨N3 + R1, ?_, ?_⟩
  · have hmul : 2 * k = (4 + 2 * T) + 2 * k3 := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (4 + 2 * T)) +> (([0] : zF) ^ (2 * k3)) +> r := by
      rw [hmul, zeros_split]
    rw [hzeros]
    follow (S1 ((([0] : zF) ^ (2 * k3)) +> r))
    follow S3
    rw [ones_sides, hlL, hsub]
  · rw [hlL, hsub] at C3
    cz_all; omega

theorem k3_max (Q : List dg) (x : dg) (a k : ℕ) (l0 r : side)
    (hQ : count3 Q = 0) (hx : tgt x) (hk : (k : ℤ) = (4 : ℤ) ^ (a + 3) - 1) :
    Run l0 TLone (Q ++ [x] ++ U (a + 1) 0) D0 ((([0] : zF) ^ (2 * k)) +> r)
      (Q ++ [sc x] ++ List.replicate (a + 2) D2) D3 r (2 * k) := by
  have P3 : 4 * (a : ℤ) + 12 ≤ (4 : ℤ) ^ (a + 3) := by
    clear hk
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show a + 1 + 3 = (a + 3) + 1 by omega, pow4_S (a + 3)]
      omega
  obtain ⟨T, L', d', R1, S1, hI', hd', hlL, hT, hlv, C1⟩ := wave_fire Q x a l0 hQ hx
  have EL := lv_snoc_len L' d'
  rw [hlL] at EL
  change lv (L' ++ [d']) = 3 * wv (L' ++ [d']) + (4 : ℤ) ^ (a + 3) at EL
  set k2 := k - 4 - T
  have hk2_def : (k2 : ℤ) = (k : ℤ) - 4 - (T : ℤ) := by omega
  have hk2 : 3 * (wv (L' ++ [d']) + (k2 : ℤ)) = 2 * (4 : ℤ) ^ (L'.length + 1) - 5 := by
    rw [hlL]
    change 3 * (wv (L' ++ [d']) + (k2 : ℤ)) = 2 * (4 : ℤ) ^ (a + 3) - 5
    omega
  have hQs : count3 (Q ++ [sc x]) = 0 := count3_snoc Q (sc x) hQ (sc_ne3 x hx)
  obtain ⟨N2, S2, C2⟩ :=
    count_maxQ TLone (Q ++ [sc x]) dtl hQs k2 L' d' (l0 <~ (([1] : zF) ^ R1)) hI' hd' hk2
  rw [hlL] at S2 C2
  have hc : RP TLone [] ((Q ++ [sc x]) ++ List.replicate (a + 2) D2) [] TLone ((Q ++ [sc x]) ++
    List.replicate (a + 2) D2).reverse := by
    rw [← List.append_nil ((Q ++ [sc x]) ++ List.replicate (a + 2) D2).reverse]
    apply rp_copy
    rw [count3_app, hQs, count3_repeat2]
  have hnn : (Q ++ [sc x]) ++ List.replicate (a + 2) D2 ≠ [] := by
    rw [List.append_assoc]; exact app_cons_nn Q (sc x) _
  have I3 : IInc TLone ((Q ++ [sc x]) ++ List.replicate (a + 2) D2) D1 ((Q ++ [sc x]) ++
    List.replicate (a + 2) D2) D2 [1, 1, 1] := by
    have h :=
      II_low1' TLone ((Q ++ [sc x]) ++ List.replicate (a + 2) D2) [] ((Q ++ [sc x]) ++
        List.replicate (a + 2) D2).reverse hnn hc
    simpa [List.reverse_reverse] using h
  have I4 : IInc TLone ((Q ++ [sc x]) ++ List.replicate (a + 2) D2) D2 ((Q ++ [sc x]) ++
    List.replicate (a + 2) D2) D3 [] :=
    IInc.II_fast _ D2 (Or.inr rfl)
  refine ⟨3 + N2 + R1, ?_, ?_⟩
  · have hmul : 2 * k = (4 + 2 * T) + (2 * k2 + 4) := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (4 + 2 * T)) +> (([0] : zF) ^ (2 * k2)) +> (([0] : zF) ^ 4) +> r := by
      rw [hmul, zeros_split (4 + 2 * T) (2 * k2 + 4), zeros_split (2 * k2) 4]
    rw [hzeros]
    follow (S1 ((([0] : zF) ^ (2 * k2)) +> (([0] : zF) ^ 4) +> r))
    follow (S2 ((([0] : zF) ^ 4) +> r))
    have h4 : (([0] : zF) ^ 4) +> r = [0, 0] +> ([0, 0] +> r) := rfl
    rw [h4]
    refine iinc_step _ _ I3 ctl ?_
    refine iinc_step _ _ I4 ctl ?_
    rw [listblank_append_nil, ones3_eq, ones_sides, ones_sides]
  · cz_all; omega

theorem end3 (Q : List dg) (l0 r : side) (hQ : count3 Q = 0) :
    (RecT l0 TLone (Q ++ [Dm, D2, D3]) D0 ((([0] : zF) ^ 6) +> r)) ==>*
      (RecT (l0 <~ [1, 1, 1]) TLone (Q ++ [Dm, D3, Dm]) D3 r) := by
  have hR : RP TLone [] (Q ++ [Dm, D2, D3]) [] TLone (Q ++ [Dm, D3, Dm]).reverse := by
    apply rp_pre TLone Q hQ
    rw [List.append_nil]
    apply RP.RP_can _ _ _ _ _ _ _ (by decide)
    apply RP.RP_can _ _ _ _ _ _ _ (by decide)
    apply RP.RP_fire _ _ D2 _ _ _ _ (Or.inr rfl)
    dsimp only [sc]
    rw [List.reverse_append]
    exact RP.RP_nil _ _
  have I1 : IInc TLone (Q ++ [Dm, D2, D3]) D0 (Q ++ [Dm, D2, D3]) D1 [] :=
    IInc.II_fast _ D0 (Or.inl rfl)
  have I2 : IInc TLone (Q ++ [Dm, D2, D3]) D1 (Q ++ [Dm, D3, Dm]) D2 [1, 1, 1] := by
    have h :=
      II_low1' TLone (Q ++ [Dm, D2, D3]) [] (Q ++
        [Dm, D3, Dm]).reverse (app_cons_nn Q Dm [D2, D3]) hR
    simpa [List.reverse_reverse] using h
  have I3 : IInc TLone (Q ++ [Dm, D3, Dm]) D2 (Q ++ [Dm, D3, Dm]) D3 [] :=
    IInc.II_fast _ D2 (Or.inr rfl)
  change (RecT l0 TLone (Q ++ [Dm, D2, D3]) D0 ([0, 0] +> [0, 0] +> [0, 0] +> r)) ==>* _
  refine iinc_step _ _ I1 ctl ?_
  refine iinc_step _ _ I2 ctl ?_
  refine iinc_step _ _ I3 ctl ?_
  rfl

theorem climb_n (Q0 : List dg) (x : dg) (hQ : count3 Q0 = 0) (hx : tgt x) :
    ∀ (n b : ℕ) (L : List dg) (d0 : dg) (l0 r : side),
      Inv L d0 → d0 ≠ Dm → (∃ d, d ∈ L ∧ d ≠ D2) →
      lv (L ++ [d0]) + 3 * (n : ℤ) + 3 ≤ 3 * (4 : ℤ) ^ (b + 1 + L.length + 1) →
      ∃ ws d R,
        ((RecT l0 TLone (Q0 ++ [x] ++ U b 0 ++ L) d0 ((([0] : zF) ^ (2 * n)) +> r)) ==>*
          (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q0 ++ ws) d r)) ∧
        R + cls ((Q0 ++ ws) ++ [d]) = cls ((Q0 ++ [x] ++ U b 0 ++ L) ++ [d0]) + 2 * n ∧
        d ≠ Dm ∧
        ((∃ b' L', ws = [x] ++ U b' 0 ++ L' ∧ Inv L' d ∧ (∃ e, e ∈ L' ∧ e ≠ D2) ∧
          b' + L'.length = b + L.length ∧
            lv (L' ++ [d]) = lv (L ++ [d0]) + 3 * (n : ℤ)) ∨
         (∃ L', ws = [sc x] ++ L' ∧ Inv L' d ∧ L'.length = b + 1 + L.length ∧
            lv (L' ++ [d]) = lv (L ++ [d0]) + 3 * (n : ℤ))) := by
  intro n
  induction n with
  | zero =>
    intro b L d0 l0 r hI hd0 hxl _
    refine ⟨[x] ++ U b 0 ++ L, d0, 0, ?_, by
      simp [List.append_assoc], hd0, Or.inl ⟨b, L, rfl, hI, hxl, rfl, by omega⟩⟩
    simp only [Nat.mul_zero, pow_zero_list, listblank_append_nil, List.append_assoc]
    rfl
  | succ n ih =>
    intro b L d0 l0 r hI hd0 hxl hb
    obtain ⟨L1, d1, N, hII, hI1, hd1, hl, hv, hc⟩ := iinc_exists L d0 dtl hI hd0 (fun _ => hxl)
    obtain ⟨k, hk, hfast, hslow, hL⟩ :=
      iinc_liftg (ctxF Q0 x b) (ctF x b) N hII (fun i _ => ctxF_ok TLone Q0 x b i ctl hQ hx) dtl hI
    rw [lpow1_length] at hk
    subst hk
    have hL0 := hL 0 (by omega)
    have hctx0 : ctxF Q0 x b 0 = Q0 ++ [x] ++ U b 0 := by unfold ctxF; simp
    rw [hctx0, Nat.zero_add] at hL0
    have hElv : lv (L1 ++ [d1]) = lv (L ++ [d0]) + 3 := by
      unfold lv; simp only [List.length_append, List.length_singleton, hl, hv]; ring
    by_cases hkb : k ≤ b
    · have hctxk : ctxF Q0 x b k = Q0 ++ [x] ++ U (b - k) k := by
        unfold ctxF; simp only [hkb, ↓reduceIte]
      rw [TR_F0 x b k 0 (by omega), hctxk] at hL0
      have hx1 : ∃ d, d ∈ List.replicate k Dm ++ L1 ∧ d ≠ D2 := by
        cases k with
        | zero => rw [iinc_nil hII rfl]; simpa using hxl
        | succ k => exact ⟨Dm, List.mem_cons_self, by decide⟩
      have E1 : lv ((List.replicate k Dm ++ L1) ++ [d1]) = lv (L1 ++ [d1]) := by
        rw [List.append_assoc]; exact lv_dm k (L1 ++ [d1])
      obtain ⟨ws, d, R, S1, C1, hd', hor⟩ :=
        ih (b - k) (List.replicate k Dm ++ L1) d1 (l0 <~
          (([1] : zF) ^ (3 * k))) r (inv_dm k L1 d1 hI1) hd1 hx1
          (by rw [E1, hElv, List.length_append, List.length_replicate, hl]
              have hlen_eq : b - k + 1 + (k + L.length) + 1 = b + 1 + L.length + 1 := by omega
              rw [hlen_eq]; push_cast at hb ⊢; omega)
      refine ⟨ws, d, R + 3 * k, ?_, ?_, hd', ?_⟩
      · rw [lpow0_2]
        follow (iinc_sound l0 ((([0] : zF) ^ (2 * n)) +> r) hL0 ctl)
        have hU : Q0 ++ [x] ++ U (b - k) k ++ L1 =
          Q0 ++ [x] ++ U (b - k) 0 ++ (List.replicate k Dm ++ L1) := by
          unfold U; simp [List.append_assoc]
        rw [hU]
        follow S1
        rw [ones_sides]
      · cz_all; omega
      · rw [List.length_append, List.length_replicate, hl, E1, hElv] at hor
        rcases hor with ⟨b', L', rfl, hI', hx', hl', hv'⟩ | ⟨L', rfl, hI', hl', hv'⟩
        · exact Or.inl ⟨b', L', rfl, hI', hx', by omega, by push_cast; omega⟩
        · exact Or.inr ⟨L', rfl, hI', by omega, by push_cast; omega⟩
    · have hctxk : ctxF Q0 x b k = Q0 ++ [sc x] ++ List.replicate (b + 1) Dm := by
        unfold ctxF; simp only [hkb, ↓reduceIte]
      rw [TR_F x b k 0 (by omega) (by omega), hctxk] at hL0
      have hQs : count3 (Q0 ++ [sc x]) = 0 := count3_snoc Q0 (sc x) hQ (sc_ne3 x hx)
      have E1 : lv ((List.replicate (b + 1) Dm ++ L1) ++ [d1]) = lv (L1 ++ [d1]) := by
        rw [List.append_assoc]; exact lv_dm (b + 1) (L1 ++ [d1])
      have E2 := lv_snoc_len (List.replicate (b + 1) Dm ++ L1) d1
      rw [List.length_append, List.length_replicate, hl] at E2
      obtain ⟨ws', d0', N3, S3, hI3, hd3, hl3, hw3, C3, _⟩ :=
        incKQ TLone (Q0 ++ [sc x]) dtl hQs n (List.replicate (b + 1) Dm ++ L1) d1
          (l0 <~ (([1] : zF) ^ (3 * k + nt x))) r (inv_dm (b + 1) L1 d1 hI1) hd1
          (by rw [List.length_append, List.length_replicate, hl]; push_cast at hb ⊢; omega)
      rw [List.length_append, List.length_replicate, hl] at hl3
      have E3 := lv_snoc_len ws' d0'
      rw [hl3] at E3
      have hnt : nt x + cl (sc x) = cl x + 2 := by rcases hx with rfl | rfl | rfl <;> rfl
      refine ⟨[sc x] ++ ws', d0', N3 + (3 * k + nt x), ?_, ?_, hd3, Or.inr ⟨ws', rfl, hI3, hl3, by
        push_cast; omega⟩⟩
      · rw [lpow0_2]
        follow (iinc_sound l0 ((([0] : zF) ^ (2 * n)) +> r) hL0 ctl)
        have hassoc : Q0 ++ [sc x] ++ List.replicate (b + 1) Dm ++ L1 =
          (Q0 ++ [sc x]) ++ (List.replicate (b + 1) Dm ++ L1) := by
          simp [List.append_assoc]
        rw [hassoc]
        follow S3
        rw [ones_sides, List.append_assoc]
      · cz_all; omega

theorem settle (Q0 : List dg) (x : dg) (b : ℕ) (L : List dg) (d : dg) (k : ℕ) (l0 r : side)
    (hQ : count3 Q0 = 0) (hx : tgt x) (hI : Inv L d) (hd : d ≠ Dm) (hxl : ∃ e, e ∈ L ∧ e ≠ D2)
    (hk : 2 * b + 2 ≤ k) (hb : lv (L ++
      [d]) + 3 * (k : ℤ) + 3 ≤ 3 * (4 : ℤ) ^ (b + 1 + L.length + 1)) :
    ∃ L3 d3 R,
      ((RecT l0 TLone (Q0 ++ [x] ++ U b 0 ++ L) d ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ R)) TLone (Q0 ++ [sc x] ++ L3) d3 r)) ∧
      Inv L3 d3 ∧ d3 ≠ Dm ∧ L3.length = b + 1 + L.length ∧
      lv (L3 ++ [d3]) = lv (L ++ [d]) + 3 * (k : ℤ) ∧
      R + cls ((Q0 ++ [sc x] ++ L3) ++ [d3]) = cls ((Q0 ++ [x] ++ U b 0 ++ L) ++ [d]) + 2 * k := by
  obtain ⟨T, L', d', R1, S1, hI', hd', hl', hT, hlv, C1⟩ :=
    s3_climb Q0 x (2 * b + 2) hQ hx b L d l0 (by cases par d <;> simp) hI hd hxl
  have hQs : count3 (Q0 ++ [sc x]) = 0 := count3_snoc Q0 (sc x) hQ (sc_ne3 x hx)
  have E2 := lv_snoc_len L' d'
  rw [hl'] at E2
  obtain ⟨ws', d0', N3, S3, hI3, hd3, hl3, hw3, C3, _⟩ :=
    incKQ TLone (Q0 ++ [sc x]) dtl hQs (k - T) L' d' (l0 <~
      (([1] : zF) ^ R1)) r hI' hd' (by rw [hl']; omega)
  rw [hl'] at hl3
  have E3 := lv_snoc_len ws' d0'
  rw [hl3] at E3
  refine ⟨ws', d0', N3 + R1, ?_, hI3, hd3, hl3, by omega, ?_⟩
  · have hmul : 2 * k = 2 * T + 2 * (k - T) := by omega
    have hzeros : (([0] : zF) ^ (2 * k)) +> r =
        (([0] : zF) ^ (2 * T)) +> (([0] : zF) ^ (2 * (k - T))) +> r := by
      rw [hmul, zeros_split]
    rw [hzeros]
    follow (S1 ((([0] : zF) ^ (2 * (k - T))) +> r))
    follow S3
    rw [ones_sides]
  · cz_all; omega

theorem phaseA (L : List dg) (N : ℕ) (hLr : scan false L = some true) :
    ∀ (s r : ℕ) (l0 : side) (B : List dg) (d : dg) (tape : side),
      2 ≤ r → 2 * (r + s) + L.length ≤ N + 1 →
      6 * (N : ℤ) + 1 ≤ lv (gw L r) →
      Inv B d → d ≠ Dm → B.length = N - r → lv (B ++ [d]) = lv (gw L r) →
      ∃ B' d' R,
        ((RecT l0 TLone (zm r ++ B) d (SG (N - r + 1) s +> tape)) ==>*
          (RecT (l0 <~ (([1] : zF) ^ R)) TLone (zm (r + s) ++ B') d' tape)) ∧
        Inv B' d' ∧ d' ≠ Dm ∧ B'.length = N - (r + s) ∧ lv (B' ++ [d']) = lv (gw L (r + s)) ∧
        R + cls ((zm (r + s) ++ B') ++ [d']) =
          cls ((zm r ++ B) ++ [d]) + (SG (N - r + 1) s).length := by
  intro s
  induction s with
  | zero =>
    intro r l0 B d tape _ _ _ hI hd hl hv
    refine ⟨B, d, 0, ?_, hI, hd, hl, hv, by simp [SG]⟩
    simp only [Nat.add_zero, SG, pow_zero_list, listblank_append_nil]
    rfl
  | succ s ih =>
    intro r l0 B d tape hr hN hg hI hd hl hv
    have CL : (SG (N - r + 1) (s + 1)).length =
      6 + 2 * (4 ^ (N - r + 1) - 1) + (SG (N - (r + 1) + 1) s).length := by
      rw [SG_len]; congr 3; omega
    rw [SG_S]
    have hup := lv_upper (gw L r) (L.length + r - 1) (gw_ok L r hLr) (by rw [gw_length L r hr])
    set M0 := N - r + 1
    have hI1 : Inv (B ++ [d]) D0 := absorb_inv B d hI
    have E1 : lv ((B ++ [d]) ++ [D0]) = 4 * lv (gw L r) := by rw [lv_zero, hv]
    have hk := pow4_nat M0
    have L1 : (B ++ [d]).length = M0 := by simp [hl, M0]
    have Pa : (4 : ℤ) ^ (L.length + r - 1 + 1) ≤ (4 : ℤ) ^ (M0 - 1) := pow4_mono _ _ (by omega)
    have PS := pow4_S (L.length + r - 1)
    have PS' := pow4_S (M0 - 1)
    have hM0 : M0 - 1 + 1 = M0 := by omega
    rw [hM0] at PS'
    obtain ⟨B1, d1, R1, S1, hI2, hd2, hl2, hv2, C1⟩ :=
      pa_step (zm r) (B ++ [d]) D0 (4 ^ M0 - 1) l0 (SG (M0 - 1) s +> tape)
        (count3_zm r) hI1 (by decide) (by rw [L1]; omega) (by rw [L1]; omega) (by rw [L1]; omega)
          (by rw [L1]; omega)
    rw [L1, E1, hk] at hv2
    rw [L1] at hl2
    have Eg : lv (B1 ++ [d1]) = lv (gw L (r + 1)) := by rw [gw_step L r hr]; omega
    have hg1 : 6 * (N : ℤ) + 1 ≤ lv (gw L (r + 1)) := by rw [gw_step L r hr]; omega
    have hpred : M0 - 1 = N - (r + 1) + 1 := by omega
    obtain ⟨B', d', R2, S2, hI', hd', hl', hv', C2⟩ :=
      ih (r + 1) (l0 <~
        (([1] : zF) ^ R1)) B1 d1 tape (by omega) (by omega) hg1 hI2 hd2 (by omega) Eg
    have hradd : r + (s + 1) = r + 1 + s := by omega
    rw [hradd]
    refine ⟨B', d', R2 + R1, ?_, hI', hd', hl', hv', ?_⟩
    · follow (recT_absorb l0 TLone (zm r ++ B) d (([0] : zF) ^ (2 * (4 ^ M0 - 1)) +>
        SG (M0 - 1) s +> tape))
      rw [List.append_assoc]
      follow S1
      rw [zm_snoc, hpred]
      follow S2
      rw [ones_sides]
    · rw [CL]; cz_all; omega

omit S in
theorem scan_dms (s : Bool) (a : ℕ) (Y : List dg) :
    scan s (List.replicate a Dm ++ D1 :: Y) = scan true Y := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih => exact ih true

omit S in
theorem inv_tail (a c : ℕ) : Inv (List.replicate a Dm ++ [D1, D1] ++ List.replicate c D2 ++
    [D3]) D0 := by
  unfold Inv ok
  dsimp only [lowc]
  have hassoc : (List.replicate a Dm ++ [D1, D1] ++ List.replicate c D2 ++ [D3]) ++ [D0] =
      List.replicate a Dm ++ D1 :: (D1 :: List.replicate c D2 ++ [D3, D0]) := by
    simp [List.append_assoc]
  rw [hassoc, scan_dms]
  clear hassoc
  dsimp only [scan, List.cons_append]
  induction c with
  | zero => decide
  | succ c ih => exact ih

omit S in
theorem lv11 : lv [D1, D1] = 31 := rfl

omit S in
theorem pow4_c4 (c : ℕ) : 64 * (4 : ℤ) ^ (c + 1) ≤ (4 : ℤ) ^ (c + 4) := by
  have heq : c + 4 = c + 1 + 1 + 1 + 1 := by omega
  rw [heq, pow4_S (c + 1 + 1 + 1), pow4_S (c + 1 + 1), pow4_S (c + 1)]
  have h := pow4_ge1 c
  omega

omit S in
theorem pow4_big (n : ℕ) (hn : 1 ≤ n) : 6 * (n : ℤ) + 21 ≤ 3 * (4 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have h := ih (by omega)
      rw [pow4_S (n + 1 + 1)]
      push_cast at h ⊢
      omega

omit S in
theorem pow4_add2 (n : ℕ) : (4 : ℤ) ^ (n + 2) = 16 * (4 : ℤ) ^ n := by
  rw [pow4_S (n + 1), pow4_S n]; ring

theorem tstep (Q0 : List dg) (s k' c : ℕ) (l0 tape : side)
    (hQ : count3 Q0 = 0) (hm : 6 * ((k' + c + 3 : ℕ) : ℤ) + 7 ≤ 132 * (4 : ℤ) ^ (c + 1) + 1) :
    Run l0 TLone (Q0 ++ zm s ++ List.replicate (k' + 1) Dm ++ [D1, D1] ++ List.replicate c D2) D3
      ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (k' + c + 4) - 1))) +> tape))
      (Q0 ++ zm s ++ [D0] ++ List.replicate k' Dm ++ [D1, D1] ++ List.replicate (c + 1) D2) D3 tape
      (6 + 2 * (4 ^ (k' + c + 4) - 1)) := by
  set B := List.replicate k' Dm ++ [D1, D1] ++ List.replicate c D2 ++ [D3]
  have hQs : count3 (Q0 ++ zm s) = 0 := by rw [count3_app, hQ, count3_zm]
  have LB : B.length = k' + c + 3 := by simp [B]; omega
  have EB : lv (B ++ [D0]) = 132 * (4 : ℤ) ^ (c + 1) + 4 := by
    rw [lv_zero]; unfold B
    have hassoc : List.replicate k' Dm ++ [D1, D1] ++ List.replicate c D2 ++ [D3] =
        List.replicate k' Dm ++ ([D1, D1] ++ List.replicate c D2 ++ [D3]) := by
          simp [List.append_assoc]
    rw [hassoc, lv_dm, lv_X2s3, lv11]; ring
  have EC : lv (([D1, D1] ++ List.replicate (c + 1) D2) ++ [D3]) = 132 * (4 : ℤ) ^ (c + 1) + 1 := by
    rw [lv_X2s3 [D1, D1] (c + 1), lv11, pow4_S (c + 1)]; ring
  have P5 : (4 : ℤ) ^ (c + 4) ≤ (4 : ℤ) ^ (k' + c + 3 + 1) := pow4_mono _ _ (by omega)
  have P6 := pow4_c4 c
  have hc_pos : ∀ z ∈ [D1, D1] ++ List.replicate (c + 1) D2, pos012 z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (Or.inl rfl)
      · rw [List.mem_singleton] at hz; subst hz; exact Or.inr (Or.inl rfl)
    · exact pos012_repeat2 (c + 1) z hz
  have hpow4 : (4 : ℤ) ^ (k' + c + 3 + 1) = (4 : ℤ) ^ (k' + c + 4) := by congr 1
  obtain ⟨R, S1, C1⟩ :=
    xstep (Q0 ++ zm s) Dm B D0 ([D1, D1] ++ List.replicate (c + 1) D2) D3 (4 ^ (k' + c + 4) - 1)
      l0 tape hQs (Or.inl rfl) (inv_tail k' c) (by decide) (by omega) hc_pos (by decide)
      (by simp [LB]) (by rw [LB]; omega) (by rw [EC, EB, LB, pow4_nat, hpow4]; ring)
      (by rw [EC, LB]; omega) (by rw [EC, LB]; omega)
  have hsub : B.length - ([D1, D1] ++ List.replicate (c + 1) D2).length = k' := by
    rw [LB]; simp
  rw [hsub] at S1 C1
  refine ⟨R, ?_, ?_⟩
  · follow (recT_absorb l0 TLone (Q0 ++ zm s ++ List.replicate (k' + 1) Dm ++ [D1, D1] ++
      List.replicate c D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (k' + c + 4) - 1))) +> tape))
    have hassoc1 : (Q0 ++ zm s ++ List.replicate (k' + 1) Dm ++ [D1, D1] ++ List.replicate c D2) ++
      [D3] =
        (Q0 ++ zm s) ++ [Dm] ++ B := by
      unfold B; rw [List.replicate_succ]; simp [List.append_assoc]
    rw [hassoc1]
    follow S1
    dsimp only [sc]
    simp only [List.append_assoc]
    rfl
  · unfold B at C1
    cz_all; omega

theorem tinner (Q0 : List dg) (hQ : count3 Q0 = 0) :
    ∀ (u s c : ℕ) (l0 tape : side),
      6 * ((2 * u + c + 3 : ℕ) : ℤ) + 7 ≤ 132 * (4 : ℤ) ^ (c + 1) + 1 →
      Run l0 TLone (Q0 ++ zm s ++ List.replicate (2 * u + 1) Dm ++ [D1, D1] ++
        List.replicate c D2) D3
        (SG (2 * u + c + 4) (u + 1) +> tape)
        (Q0 ++ zm (s + u) ++ [D0] ++ [D1, D1] ++ List.replicate (c + (u + 1)) D2) D3 tape
        (SG (2 * u + c + 4) (u + 1)).length := by
  intro u
  induction u with
  | zero =>
    intro s c l0 tape hm
    obtain ⟨R, S1, C1⟩ := tstep Q0 s 0 c l0 ([] +> tape) hQ (by simpa using hm)
    refine ⟨R, ?_, ?_⟩
    · rw [SG_S]
      dsimp only [SG, Nat.mul_zero, Nat.zero_add]
      simpa [List.replicate, List.append_assoc] using S1
    · rw [SG_len]
      dsimp only [SG, List.length_nil, Nat.mul_zero, Nat.zero_add]
      cz_all; omega
  | succ u ih =>
    intro s c l0 tape hm
    have heq1 : 2 * (u + 1) + c + 4 = (2 * u + 1 + 1) + c + 4 := by omega
    have heq2 : 2 * (u + 1) + 1 = (2 * u + 1 + 1) + 1 := by omega
    rw [heq1, heq2, SG_S]
    obtain ⟨R1, S1, C1⟩ :=
      tstep Q0 s (2 * u + 1 + 1) c l0 (SG ((2 * u + 1 + 1) + c + 4 - 1) (u + 1) +> tape)
      hQ (by push_cast at hm ⊢; omega)
    have hpred : (2 * u + 1 + 1) + c + 4 - 1 = 2 * u + (c + 1) + 4 := by omega
    have P := pow4_mono (c + 1) (c + 2) (by omega)
    obtain ⟨R2, S2, C2⟩ := ih (s + 1) (c + 1) (l0 <~ (([1] : zF) ^ R1)) tape
      (by rw [pow4_S (c + 1)]; push_cast at hm ⊢; omega)
    refine ⟨R2 + R1, ?_, ?_⟩
    · follow S1
      rw [hpred]
      have hzm : Q0 ++ zm s ++ [D0] ++ List.replicate (2 * u + 1 + 1) Dm ++ [D1, D1] ++
        List.replicate (c + 1) D2 =
          Q0 ++ zm (s + 1) ++ List.replicate (2 * u + 1) Dm ++ [D1, D1] ++
            List.replicate (c + 1) D2 := by
        rw [List.replicate_succ, ← zm_snoc]; simp [List.append_assoc]
      rw [hzm]
      follow S2
      rw [ones_sides]
      have hs : s + 1 + u = s + (u + 1) := by omega
      have hc : c + 1 + (u + 1) = c + (u + 1 + 1) := by omega
      rw [hs, hc]
    · rw [SG_len, hpred]
      cz_all; omega

theorem ttail (Q0 : List dg) (x1 : dg) (c : ℕ) (l0 tape : side)
    (hQ : count3 Q0 = 0) (hx : tgt x1) (hc : 1 ≤ c) :
    Run l0 TLone (Q0 ++ [x1] ++ [D1] ++ List.replicate c D2) D3 (SG (c + 2) 2 +> tape)
      (Q0 ++ [sc x1] ++ [Dm, Dm, Dm] ++ List.replicate c D2) D3 tape (SG (c + 2) 2).length := by
  have hQ1 : count3 (Q0 ++ [x1]) = 0 := count3_snoc Q0 x1 hQ (tgt_ne3 x1 hx)
  obtain ⟨R1, S1, C1⟩ := k3_max (Q0 ++ [x1]) D1 (c - 1) (4 ^ (c + 2) - 1) l0 (SG (c + 1) 1 +> tape)
    hQ1 (Or.inr (Or.inr rfl)) (by rw [pow4_nat]; congr 2; omega)
  have E := lv_2s3 c
  have PL := pow4_big c hc
  have PM : (4 : ℤ) ^ (c + 1 + 3) = 64 * (4 : ℤ) ^ (c + 1) := by
    rw [show c + 1 + 3 = (c + 1 + 1) + 2 by omega, pow4_add2 (c + 1 + 1), pow4_S (c + 1)]; ring
  obtain ⟨R2, S2, C2⟩ :=
    k3_low Q0 x1 (c + 1) (List.replicate c D2) D3 3 (4 ^ (c + 1) - 1)
      (l0 <~ (([1] : zF) ^ R1)) tape hQ hx (pos012_repeat2 c) (by decide)
      (by simp; omega) (by rw [pow4_nat, E]; omega) (by rw [E]; omega) (by rw [E]; omega)
  refine ⟨R2 + R1, ?_, ?_⟩
  · rw [SG_S (c + 2) 1]
    follow (recT_absorb l0 TLone (Q0 ++ [x1] ++ [D1] ++ List.replicate c D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (c + 2) - 1))) +> SG (c + 1) 1 +> tape))
    have hassoc1 : (Q0 ++ [x1] ++ [D1] ++ List.replicate c D2) ++ [D3] =
        (Q0 ++ [x1]) ++ [D1] ++ U (c - 1 + 1) 0 := by
      unfold U; rw [show c - 1 + 1 = c by omega]; simp [List.append_assoc]
    rw [hassoc1]
    follow S1
    dsimp only [sc]
    rw [SG_S (c + 1) 0]
    dsimp only [SG, listblank_append_nil]
    follow (recT_absorb (l0 <~ (([1] : zF) ^ R1)) TLone ((Q0 ++ [x1]) ++ [D2] ++
      List.replicate (c - 1 + 2) D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (c + 1) - 1))) +> tape))
    have hassoc2 : ((Q0 ++ [x1]) ++ [D2] ++ List.replicate (c - 1 + 2) D2) ++ [D3] =
        Q0 ++ [x1] ++ U (c + 1 + 1) 0 := by
      unfold U
      rw [show c - 1 + 2 = c + 1 by omega]
      simp [List.append_assoc, List.replicate_succ]
    rw [hassoc2]
    follow S2
    rw [ones_sides]
    rfl
  · rw [SG_len (c + 2) 1, show c + 2 - 1 = c + 1 by omega, SG_len (c + 1) 0]
    dsimp only [SG, List.length_nil]
    cz_all; omega

theorem phaseB (P : List dg) (hP : count3 P = 0) :
    ∀ (s q j : ℕ) (l0 tape : side),
      s + 1 ≤ j →
      Run l0 TLone (P ++ zm q ++ [Dm] ++ List.replicate j D2) D3 (SG j s +> tape)
        (P ++ zm (q + s) ++ [Dm] ++ List.replicate (j - s) D2) D3 tape (SG j s).length := by
  intro s
  induction s with
  | zero =>
    intro q j l0 tape _
    refine ⟨0, ?_, by simp [SG]⟩
    simp only [Nat.add_zero, Nat.sub_zero, SG, pow_zero_list, listblank_append_nil]
    rfl
  | succ s ih =>
    intro q j l0 tape hj
    have hQ : count3 (P ++ zm q) = 0 := by rw [count3_app, hP, count3_zm]
    have E := lv_2s3 (j - 1)
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1] at E
    have PL := pow4_lin (j - 2)
    have hj2 : j - 2 + 2 = j := by omega
    rw [hj2] at PL
    have PM : (4 : ℤ) ^ (j - 1 + 3) = 16 * (4 : ℤ) ^ j := by
      rw [show j - 1 + 3 = j + 2 by omega]; exact pow4_add2 j
    obtain ⟨R1, S1, C1⟩ :=
      k3_low (P ++ zm q) Dm (j - 1) (List.replicate (j - 1) D2) D3 2 (4 ^ j - 1) l0
        (SG (j - 1) s +> tape) hQ (Or.inl rfl) (pos012_repeat2 (j - 1)) (by decide)
        (by simp; omega) (by rw [pow4_nat, E]; omega) (by rw [E]; omega) (by rw [E]; omega)
    obtain ⟨R2, S2, C2⟩ := ih (q + 1) (j - 1) (l0 <~ (([1] : zF) ^ R1)) tape (by omega)
    refine ⟨R2 + R1, ?_, ?_⟩
    · rw [SG_S]
      follow (recT_absorb l0 TLone (P ++ zm q ++ [Dm] ++ List.replicate j D2) D3
        ((([0] : zF) ^ (2 * (4 ^ j - 1))) +> SG (j - 1) s +> tape))
      have hassoc1 : (P ++ zm q ++ [Dm] ++ List.replicate j D2) ++ [D3] =
          (P ++ zm q) ++ [Dm] ++ U (j - 1 + 1) 0 := by
        unfold U; rw [hj1]; simp [List.append_assoc]
      rw [hassoc1]
      follow S1
      dsimp only [sc, List.replicate]
      have hzm : (P ++ zm q) ++ [D0] ++ [Dm, Dm] ++ List.replicate (j - 1) D2 =
          P ++ zm (q + 1) ++ [Dm] ++ List.replicate (j - 1) D2 := by
        rw [← zm_snoc]; simp [List.append_assoc]
      rw [hzm]
      follow S2
      rw [ones_sides, show q + 1 + s = q + (s + 1) by omega, show j - 1 - s = j - (s + 1) by omega]
    · rw [SG_len]
      cz_all; omega

theorem s3_end (P : List dg) (q : ℕ) (l0 tape : side) (hP : count3 P = 0) :
    (RecT l0 TLone (P ++ zm (q + 1) ++ [Dm] ++ List.replicate 1 D2) D3 (SG 1 1 +>
      [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> tape)) ==>*
      (RecT (l0 <~ [1, 1, 1]) TLone ((P ++ zm q ++ [D0]) ++ [Dm, Dm, D3, Dm, D3, D0]) D0 tape) := by
  rw [SG_S]
  dsimp only [SG, listblank_append_nil]
  follow (recT_absorb l0 TLone (P ++ zm (q + 1) ++ [Dm] ++ List.replicate 1 D2) D3
    ((([0] : zF) ^ 6) +> [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> tape))
  have hQ : count3 (P ++ zm (q + 1)) = 0 := by rw [count3_app, hP, count3_zm]
  have hassoc1 : (P ++ zm (q + 1) ++ [Dm] ++ List.replicate 1 D2) ++ [D3] =
      (P ++ zm (q + 1)) ++ [Dm, D2, D3] := by simp [List.append_assoc]
  rw [hassoc1]
  follow (end3 (P ++ zm (q + 1)) l0 ([1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> tape) hQ)
  follow (recT_absorb (l0 <~ [1, 1, 1]) TLone ((P ++ zm (q + 1)) ++
    [Dm, D3, Dm]) D3 ([1, 1, 1, 1, 1, 1] +> tape))
  follow (recT_absorb (l0 <~ [1, 1, 1]) TLone (((P ++ zm (q + 1)) ++ [Dm, D3, Dm]) ++ [D3]) D0 tape)
  have hassoc2 : (((P ++ zm (q + 1)) ++ [Dm, D3, Dm]) ++ [D3]) ++ [D0] =
      (P ++ zm q ++ [D0]) ++ [Dm, Dm, D3, Dm, D3, D0] := by
    rw [← zm_snoc]; simp [List.append_assoc]
  rw [hassoc2]

theorem xpat (Q : List dg) (x : dg) (B : List dg) (d : dg) (a : ℕ) (A : List dg) (z : dg) (e : ℕ) (C
: List dg) (y : dg)
    (k1 k2 : ℕ) (l0 r : side)
    (hQ : count3 Q = 0) (hx : tgt x) (hI : Inv B d) (hd : d ≠ Dm) (hl : 2 ≤ B.length)
    (hA : ∀ w ∈ A, pos012 w) (hz : z = D1 ∨ z = D2) (hC : ∀ w ∈ C, pos012 w) (hy : y ≠ Dm)
    (he : 1 ≤ e) (he2 : 2 ≤ e + C.length) (hlen : a + A.length + 1 + e + C.length = B.length)
    (hv : lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ (B.length + 1))
    (hid : lv ((A ++ [pz z] ++ List.replicate (e + C.length) D2) ++ [D1]) =
      lv (B ++ [d]) + 3 * (k1 : ℤ) - 3 * (4 : ℤ) ^ (B.length + 1))
    (hm : 6 * (B.length : ℤ) + 7 ≤ lv ((A ++ [pz z] ++ List.replicate (e + C.length) D2) ++ [D1]))
    (ht : lv ((A ++ [pz z] ++ List.replicate (e + C.length) D2) ++
      [D1]) + 3 ≤ 3 * (4 : ℤ) ^ (B.length + 1))
    (hk2 : 3 * (k2 : ℤ) =
      lv (C ++ [y]) + 5) (hm2 : 6 * ((e + C.length : ℕ) : ℤ) + 7 ≤ lv (C ++ [y])) :
    Run l0 TLone (Q ++ [x] ++ B) d ((([0] : zF) ^ (2 * (k1 + k2))) +> r)
      (Q ++ [sc x] ++ List.replicate a Dm ++ A ++ [z] ++ List.replicate e Dm ++
        C) y r (2 * (k1 + k2)) := by
  have hc0 : ∀ w ∈ A ++ [pz z] ++ List.replicate (e + C.length) D2, pos012 w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hA w hw
      · rw [List.mem_singleton] at hw
        subst hw
        rcases hz with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    · exact pos012_repeat2 (e + C.length) w hw
  have Lc0 : (A ++ [pz z] ++ List.replicate (e + C.length) D2).length =
    A.length + 1 + e + C.length := by
    simp; omega
  obtain ⟨R1, S1, C1⟩ :=
    xstep Q x B d (A ++ [pz z] ++
      List.replicate (e + C.length) D2) D1 k1 l0 ((([0] : zF) ^ (2 * k2)) +>
        r) hQ hx hI hd hl hc0 (by decide) (by rw [Lc0]; omega) hv hid hm ht
  have hQ2 : count3 ((Q ++ [sc x]) ++ (List.replicate a Dm ++ A)) = 0 := by
    rw [count3_app, count3_app, count3_app, hQ, count3_repeatm, count3_pos012 A hA,
      count3_one (sc x) (sc_ne3 x hx)]
  obtain ⟨R2, S2, C2⟩ :=
    pat_step (Q ++ [sc x]) (List.replicate a Dm ++ A) z e C y k2 (l0 <~ (([1] : zF) ^ R1)) r
    hQ2 (by rcases hz with rfl | rfl <;>
      [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]) hC hy he he2 hk2 hm2
  have hsub : B.length - (A.length + 1 + e + C.length) = a := by omega
  rw [Lc0, hsub] at S1 C1
  refine ⟨R2 + R1, ?_, ?_⟩
  · have hmul : 2 * (k1 + k2) = 2 * k1 + 2 * k2 := by omega
    have hzeros : (([0] : zF) ^ (2 * (k1 + k2))) +> r =
        (([0] : zF) ^ (2 * k1)) +> (([0] : zF) ^ (2 * k2)) +> r := by
      rw [hmul, zeros_split]
    rw [hzeros]
    follow S1
    have hassoc : Q ++ [sc x] ++ List.replicate a Dm ++
      (A ++ [pz z] ++ List.replicate (e + C.length) D2) =
        (Q ++ [sc x]) ++ (List.replicate a Dm ++ A) ++ [pz z] ++ List.replicate (e + C.length) D2 :=
          by
      simp [List.append_assoc]
    rw [hassoc]
    follow S2
    rw [ones_sides]
    simp only [List.append_assoc]
    rfl
  · cz_all; omega

omit S in
theorem gw_first (X : List dg) : lv (gw (X ++ [D1]) 2) = 4 * lv (X ++ [D2]) - 3 := by
  unfold gw
  simp only [Nat.sub_self, List.replicate, List.append_nil, lv_snoc]
  dsimp only [dv]; ring

set_option maxHeartbeats 800000 in
-- Chaining cls equalities across five sub-lemmas exceeds 200k heartbeats.
theorem first2 (e : ℕ) (Z X : List dg) (l0 rest : side)
    (he : 2 ≤ e) (_hXZ : X.length = Z.length) (hZ : 2 ≤ Z.length)
    (hI : Inv (List.replicate (e - 1) Dm ++ Z) D2)
    (hXv : lv (X ++ [D2]) = lv (Z ++ [D2]) - 12)
    (hg : 6 * ((e - 1 + Z.length : ℕ) : ℤ) + 1 ≤ lv (gw (X ++ [D1]) 2))
    (hsm : 4 * lv (X ++
      [D2]) + 6 * ((e - 1 + Z.length : ℕ) : ℤ) + 5 ≤ 3 * (4 : ℤ) ^ (e - 1 + Z.length - 1)) :
    ∃ B d R,
      ((RecT l0 TLone (List.replicate e Dm ++ Z) D2
          ((([0] : zF) ^ (2 * (4 ^ (e - 1 + Z.length + 1) - 4))) +> SG (e - 1 + Z.length) 1 +>
            rest)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ R)) TLone (zm 2 ++ B) d rest)) ∧
      Inv B d ∧ d ≠ Dm ∧ B.length = e - 1 + Z.length - 2 ∧ lv (B ++ [d]) = lv (gw (X ++ [D1]) 2) ∧
      R + cls ((zm 2 ++ B) ++ [d]) =
        cls ((List.replicate e Dm ++ Z) ++
          [D2]) + (2 * (4 ^ (e - 1 + Z.length + 1) - 4) + (SG (e - 1 + Z.length) 1).length) := by
  set N := e - 1 + Z.length
  have he_rep : List.replicate e Dm = [Dm] ++ List.replicate (e - 1) Dm := by
    rw [show e = (e - 1) + 1 by omega, List.replicate_succ]; rfl
  rw [gw_first] at hg
  set lam := lv (X ++ [D2])
  have hN : 3 ≤ N := by omega
  have LB0 : (List.replicate (e - 1) Dm ++ Z).length = N := by simp [N]
  have P0 := pow4_ge1 N
  have P1 := pow4_S N
  have P2 := pow4_S (N - 1)
  have hN1 : N - 1 + 1 = N := by omega
  rw [hN1] at P2
  have P3 := pow4_S (N + 1)
  have EZ : lv ((List.replicate (e - 1) Dm ++ Z) ++ [D2]) = lv (Z ++ [D2]) := by
    rw [List.append_assoc]; exact lv_dm (e - 1) (Z ++ [D2])
  have EZ2 := lv_snoc_len (List.replicate (e - 1) Dm ++ Z) D2
  rw [LB0] at EZ2
  obtain ⟨kmax, hkm⟩ := count_to_top (List.replicate (e - 1) Dm ++ Z) D2 (by rw [LB0]; omega)
  rw [LB0] at hkm
  have hQm : count3 [Dm] = 0 := rfl
  obtain ⟨N1, S1, C1⟩ :=
    count_maxQ TLone [Dm] dtl hQm kmax (List.replicate (e - 1) Dm ++ Z) D2 l0 hI (by decide)
    (by rw [LB0]; exact hkm)
  rw [LB0] at S1 C1
  obtain ⟨q, Eq⟩ := lv_mod3 (X ++ [D2])
  change lam = 3 * q + 1 at Eq
  have hlam : 10 ≤ lam := by
    unfold lam; rw [lv_snoc]; have := lv_ge1 X; dsimp [dv]; omega
  have hq : 3 ≤ q := by omega
  set n1 := (q - 3).toNat
  have En1 : 3 * (n1 : ℤ) = lam - 10 := by omega
  set ks := 2 * N - 2
  set k5 := 4 ^ N - 1 - ks
  have Hks : (k5 : ℤ) = (4 : ℤ) ^ N - 1 - (ks : ℤ) := by
    have hk_pow := pow4_nat N
    omega
  obtain ⟨ws, d, R3, S3, C3, hd, hor⟩ :=
    climb_n [] Dm rfl (Or.inl rfl) n1 (N - 2) [Dm] D2 (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9))
      ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * ks)) +> ((([0] : zF) ^ (2 * k5)) +> ([] +> rest))))
      inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by decide⟩
      (by have : lv ([Dm] ++ [D2]) = 10 :=
        rfl; rw [this]; dsimp; rw [show N - 2 + 1 + 1 + 1 = N + 1 by omega]; omega)
  have hlv0 : lv ([Dm] ++ [D2]) = 10 := rfl
  dsimp only [List.length_singleton] at hor
  rw [hlv0, En1] at hor
  have Hset : ∃ L3 d3 R4,
      ((RecT (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ R3)) TLone ([] ++
        ws ++ [d]) D0
          ((([0] : zF) ^ (2 * ks)) +> ((([0] : zF) ^ (2 * k5)) +> ([] +> rest)))) ==>*
        (RecT (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ R3) <~
          (([1] : zF) ^ R4)) TLone ([] ++ [D0] ++ L3) d3
          ((([0] : zF) ^ (2 * k5)) +> ([] +> rest)))) ∧
      Inv L3 d3 ∧ d3 ≠ Dm ∧ L3.length = N + 1 ∧ lv (L3 ++ [d3]) = 4 * lam + 3 * (ks : ℤ) ∧
      R4 + cls (([] ++ [D0] ++ L3) ++ [d3]) = cls (([] ++ ws ++ [d]) ++ [D0]) + 2 * ks := by
    rcases hor with ⟨b', L', rfl, hI', hx', hl', hv'⟩ | ⟨L', rfl, hI', hl', hv'⟩
    · have hb : 1 ≤ L'.length := by
        rcases hx' with ⟨e0, hin, _⟩
        cases L' with
        | nil => contradiction
        | cons _ _ => simp
      have hx_app : ∃ e0, e0 ∈ L' ++ [d] ∧ e0 ≠ D2 := by
        rcases hx' with ⟨e0, hin, hne⟩
        exact ⟨e0, List.mem_append_left _ hin, hne⟩
      obtain ⟨L3, d3, R4, S4, hI4, hd4, hl4, hv4, C4⟩ :=
        settle [] Dm b' (L' ++ [d]) D0 ks (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~
          (([1] : zF) ^ R3))
          ((([0] : zF) ^ (2 * k5)) +>
            ([] +> rest)) rfl (Or.inl rfl) (absorb_inv L' d hI') (by decide) hx_app
          (by omega)
          (by rw [lv_zero, hv', List.length_append, List.length_singleton,
            show b' + 1 + (L'.length + 1) + 1 = N + 1 + 1 by omega]; omega)
      rw [List.length_append, List.length_singleton] at hl4
      rw [lv_zero, hv'] at hv4
      refine ⟨L3, d3, R4, ?_, hI4, hd4, by omega, by omega, ?_⟩
      · simpa only [List.nil_append, List.append_assoc, sc] using S4
      · cz_all; omega
    · have hlL : (L' ++ [d]).length = N + 1 := by simp [hl']; omega
      have E4 := lv_snoc_len (L' ++ [d]) D0
      rw [hlL, lv_zero, hv'] at E4
      obtain ⟨L3, d3, R4, S4, hI4, hd4, hl4, hw4, C4, _⟩ :=
        incKQ TLone [D0] dtl rfl ks (L' ++ [d]) D0 (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~
          (([1] : zF) ^ R3))
          ((([0] : zF) ^ (2 * k5)) +>
            ([] +> rest)) (absorb_inv L' d hI') (by decide) (by rw [hlL]; omega)
      rw [hlL] at hl4
      have E5 := lv_snoc_len L3 d3
      rw [hl4] at E5
      refine ⟨L3, d3, R4, ?_, hI4, hd4, hl4, by omega, ?_⟩
      · simpa only [List.nil_append, List.append_assoc, sc] using S4
      · cz_all; omega
  obtain ⟨L3, d3, R4, S4, hI4, hd4, hl4, hv4, C4⟩ := Hset
  have hL3ne : L3 ≠ [] := by intro h; subst h; simp at hl4
  obtain ⟨B3, rfl, hI5⟩ := force_m L3 d3 hI4 hL3ne (by rw [hv4, hl4]; omega)
  dsimp only [List.length_cons] at hl4
  have hB3len : B3.length = N := by omega
  have E5 : lv ((Dm :: B3) ++ [d3]) = lv (B3 ++ [d3]) := lv_dm 1 (B3 ++ [d3])
  obtain ⟨B', d', R5, S5, hI', hd', hl', hv', C5⟩ :=
    pa_step (zm 1) B3 d3 k5 (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ R3) <~
      (([1] : zF) ^ R4)) ([] +> rest)
      (count3_zm 1) hI5 hd4 (by omega)
      (by rw [← E5, hv4, hB3len]; omega)
      (by rw [← E5, hv4, hB3len, Hks]; omega)
      (by rw [← E5, hv4, hB3len, Hks]; omega)
  have Ec0 : 4 ^ (N + 1) - 4 = kmax + 5 + n1 := by
    have hk_pow := p4nat (N + 1)
    omega
  refine ⟨B', d', R5 + R4 + R3 + 9 + N1, ?_, hI', hd', by omega, ?_, ?_⟩
  · have hmul : 2 * (4 ^ (N + 1) - 4) = 2 * kmax + 10 + 2 * n1 := by omega
    have hzeros : (([0] : zF) ^ (2 * (4 ^ (N + 1) - 4))) +> SG N 1 +> rest =
        (([0] : zF) ^ (2 * kmax)) +> (([0] : zF) ^ 10) +> (([0] : zF) ^ (2 * n1)) +> SG N 1 +>
          rest := by
      rw [hmul, zeros_split, zeros_split]
    rw [hzeros]
    have Ee : List.replicate e Dm ++ Z = [Dm] ++ (List.replicate (e - 1) Dm ++ Z) := by
      rw [he_rep, List.append_assoc]
    rw [Ee]
    follow (S1 ((([0] : zF) ^ 10) +> ((([0] : zF) ^ (2 * n1)) +> (SG N 1 +> rest))))
    have hN2 : List.replicate N D2 = List.replicate (N - 2 + 2) D2 := by congr 1; omega
    rw [hN2]
    follow (climb_startQ TLone [Dm] (N - 2) (l0 <~ (([1] : zF) ^ N1)) ((([0] : zF) ^ (2 * n1)) +>
      (SG N 1 +> rest)) dtl hQm)
    rw [SG_S N 0]
    dsimp only [SG]
    have hmul2 : 2 * (4 ^ N - 1) = 2 * ks + 2 * k5 := by omega
    have hzeros2 : (([0] : zF) ^ (2 * (4 ^ N - 1))) +> ([] +> rest) =
        (([0] : zF) ^ (2 * ks)) +> ((([0] : zF) ^ (2 * k5)) +> ([] +> rest)) := by
      rw [hmul2, zeros_split]
    rw [hzeros2]
    have hassoc0 : [Dm] ++ U (N - 2) 0 ++ [Dm] = [] ++ [Dm] ++ U (N - 2) 0 ++ [Dm] := rfl
    rw [hassoc0]
    follow S3
    follow (recT_absorb (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~
      (([1] : zF) ^ R3)) TLone ([] ++ ws) d
      ((([0] : zF) ^ (2 * ks)) +> ((([0] : zF) ^ (2 * k5)) +> ([] +> rest))))
    follow S4
    change (RecT (l0 <~ (([1] : zF) ^ N1) <~ (([1] : zF) ^ 9) <~ (([1] : zF) ^ R3) <~
      (([1] : zF) ^ R4)) TLone
      (zm 1 ++ B3) d3 ((([0] : zF) ^ (2 * k5)) +> ([] +> rest))) ==>* _
    follow S5
    have hzm2 : zm 1 ++ [D0, Dm] ++ B' = zm 2 ++ B' := rfl
    rw [hzm2, listblank_append_nil, ones_sides, ones_sides, ones_sides, ones_sides]
  · rw [hv', ← E5, hv4, Hks, gw_first, hB3len]; omega
  · have hSG1 : (SG N 1).length = 6 + 2 * (4 ^ N - 1) := by rw [SG_len]; rfl
    rw [hSG1, he_rep]
    simp only [cls_app, cls_rep2, cls_dm, cls_U, cls_zm, cls, cl,
      List.cons_append, List.nil_append] at C1 C3 C4 C5 ⊢
    omega

theorem xstep_auto (Q : List dg) (x : dg) (B : List dg) (d : dg) (c : List dg) (y : dg) (l0 r :
side)
    (hQ : count3 Q = 0) (hx : tgt x) (hI : Inv B d) (hd : d ≠ Dm) (hl : 2 ≤ B.length)
    (hc : ∀ z ∈ c, pos012 z) (hy : y ≠ Dm) (hlc : c.length ≤ B.length)
    (hrel : lv (c ++ [y]) + 3 = lv (B ++ [d]))
    (hv : lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ (B.length + 1))
    (hm : 6 * (B.length : ℤ) + 7 ≤ lv (c ++ [y])) :
    Run l0 TLone (Q ++ [x] ++ B) d ((([0] : zF) ^ (2 * (4 ^ (B.length + 1) - 1))) +> r)
      (Q ++ [sc x] ++ List.replicate (B.length - c.length) Dm ++
        c) y r (2 * (4 ^ (B.length + 1) - 1)) := by
  have hpow := pow4_nat (B.length + 1)
  exact xstep Q x B d c y (4 ^ (B.length + 1) - 1) l0 r hQ hx hI hd hl hc hy hlc hv (by omega) hm
    (by omega)

omit S in
theorem dv_pz (z : dg) (hz : z = D0 ∨ z = D1 ∨ z = D2) : dv (pz z) = dv z - 1 := by
  rcases hz with rfl | rfl | rfl <;> rfl

omit S in
theorem pat_rel (A : List dg) (z : dg) (e : ℕ) (C : List dg) (y : dg) (hz : z = D0 ∨ z = D1 ∨ z =
D2) :
    lv ((A ++ [pz z] ++ List.replicate (e + C.length) D2) ++ [D1]) + lv (C ++ [y]) + 5 =
      lv (A ++ [z] ++ List.replicate e Dm ++ C ++ [y]) := by
  have hassoc1 : (A ++ [pz z] ++ List.replicate (e + C.length) D2) ++ [D1] =
      A ++ ((pz z) :: (List.replicate (e + C.length) D2 ++ [D1])) := by simp [List.append_assoc]
  have hassoc2 : A ++ [z] ++ List.replicate e Dm ++ C ++ [y] =
      A ++ (z :: (List.replicate e Dm ++ (C ++ [y]))) := by simp [List.append_assoc]
  rw [hassoc1, hassoc2, lv_app A, lv_app A, lv_cons, lv_cons, lv_dm, lv_2s1, dv_pz z hz]
  simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
  have h1 : e + C.length + 1 = e + (C.length + 1) := by omega
  rw [h1]; ring

theorem xpat_auto (Q : List dg) (x : dg) (B : List dg) (d : dg) (a : ℕ) (A : List dg) (z : dg) (e :
ℕ) (C : List dg) (y : dg)
    (l0 r : side)
    (hQ : count3 Q = 0) (hx : tgt x) (hI : Inv B d) (hd : d ≠ Dm) (hl : 2 ≤ B.length)
    (hA : ∀ w ∈ A, pos012 w) (hz : z = D1 ∨ z = D2) (hC : ∀ w ∈ C, pos012 w) (hy : y ≠ Dm)
    (he : 1 ≤ e) (he2 : 2 ≤ e + C.length) (hlen : a + A.length + 1 + e + C.length = B.length)
    (hrel : lv (A ++ [z] ++ List.replicate e Dm ++ C ++ [y]) + 3 = lv (B ++ [d]))
    (hv : lv (B ++ [d]) + 5 ≤ 3 * (4 : ℤ) ^ (B.length + 1))
    (hm1 : 6 * (B.length : ℤ) + 12 + lv (C ++ [y]) ≤ lv (A ++ [z] ++ List.replicate e Dm ++ C ++
      [y]))
    (hm2 : 6 * ((e + C.length : ℕ) : ℤ) + 7 ≤ lv (C ++ [y])) :
    Run l0 TLone (Q ++ [x] ++ B) d ((([0] : zF) ^ (2 * (4 ^ (B.length + 1) - 1))) +> r)
      (Q ++ [sc x] ++ List.replicate a Dm ++ A ++ [z] ++ List.replicate e Dm ++
        C) y r (2 * (4 ^ (B.length + 1) - 1)) := by
  have hz' : z = D0 ∨ z = D1 ∨ z = D2 := by
    rcases hz with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  have PR := pat_rel A z e C y hz'
  obtain ⟨q2, Eq2⟩ := lv_mod3 (C ++ [y])
  have G1 := lv_ge1 (C ++ [y])
  set k2 := (q2 + 2).toNat
  have hk2 : 3 * (k2 : ℤ) = lv (C ++ [y]) + 5 := by omega
  have P := pow4_nat (B.length + 1)
  have hle : k2 ≤ 4 ^ (B.length + 1) - 1 := by omega
  set k1 := 4 ^ (B.length + 1) - 1 - k2
  have hk1 : (k1 : ℤ) = (4 : ℤ) ^ (B.length + 1) - 1 - (k2 : ℤ) := by omega
  have hsum : 4 ^ (B.length + 1) - 1 = k1 + k2 := by omega
  rw [hsum]
  exact xpat Q x B d a A z e C y k1 k2 l0 r hQ hx hI hd hl hA hz hC hy he he2 hlen hv
    (by omega) (by omega) (by omega) hk2 hm2

def S3run (l0 : side) (A : List dg) (N : ℕ) (W1 : List dg) (T : side) : Prop :=
  ∃ Rt,
    ((RecT l0 TLone A D2
        ((([0] : zF) ^ (2 * (4 ^ (N + 1) - 4))) +> SG N N +> [1, 1, 1, 1, 1, 1] +>
          [1, 1, 1, 1, 1, 1] +> T)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ Rt)) TLone (W1 ++ [Dm, Dm, D3, Dm, D3, D0]) D0 T)) ∧
    Rt + cls ((W1 ++ [Dm, Dm, D3, Dm, D3, D0]) ++ [D0]) =
      cls (A ++ [D2]) + (2 * (4 ^ (N + 1) - 4) + (SG N N).length + 12)

theorem s3_skel (e : ℕ) (Z X : List dg) (N re c : ℕ) (P : List dg) (l0 rest : side)
    (he : 2 ≤ e) (hXZ : X.length = Z.length) (hZ : 2 ≤ Z.length) (hN : N = e - 1 + Z.length)
    (hI : Inv (List.replicate (e - 1) Dm ++ Z) D2) (hXv : lv (X ++ [D2]) = lv (Z ++ [D2]) - 12)
    (hL : scan false (X ++ [D1]) = some true) (hre : 2 ≤ re) (hle : 2 * re + X.length + 1 ≤ N + 1)
    (hg : 6 * (N : ℤ) + 1 ≤ lv (gw (X ++ [D1]) 2))
    (hsm : 4 * lv (X ++ [D2]) + 6 * (N : ℤ) + 5 ≤ 3 * (4 : ℤ) ^ (N - 1))
    (hc : 2 ≤ c) (hc2 : c ≤ N - re + 1) (hP : count3 P = 0)
    (hmid : ∀ (B : List dg) (d : dg) (l0' tail : side),
      Inv B d → d ≠ Dm → B.length = N - re → lv (B ++ [d]) = lv (gw (X ++ [D1]) re) →
      ∃ R,
        ((RecT l0' TLone (zm re ++ B) d (SG (N - re + 1) (N - re + 1 - c) +> tail)) ==>*
          (RecT (l0' <~ (([1] : zF) ^ R)) TLone (P ++ [Dm] ++ List.replicate c D2) D3 tail)) ∧
        R + cls ((P ++ [Dm] ++ List.replicate c D2) ++ [D3]) =
          cls ((zm re ++ B) ++ [d]) + (SG (N - re + 1) (N - re + 1 - c)).length) :
    S3run l0 (List.replicate e Dm ++ Z) N (P ++ zm (c - 2) ++ [D0]) rest := by
  have hN_split : N = 1 + ((re - 2) + ((N - re + 1 - c) + ((c - 1) + 1))) := by omega
  have h1 : N - 1 - (re - 2) = N - re + 1 := by omega
  have h2 : N - re + 1 - (N - re + 1 - c) = c := by omega
  have h3 : c - (c - 1) = 1 := by omega
  have Etape : ∀ T : side, SG N N +> T =
      SG N 1 +> SG (N - 1) (re - 2) +> SG (N - re + 1) (N - re + 1 - c) +> SG c (c - 1) +>
        SG 1 1 +> T := by
    intro T
    conv_lhs =>
      rw [show SG N N = SG N (1 + ((re - 2) + ((N - re + 1 - c) + ((c - 1) + 1)))) by
        rw [← hN_split]]
    rw [SG_split, SG_split, SG_split, SG_split, h1, h2, h3]
  have Elen : (SG N N).length =
      (SG N 1).length + (SG (N - 1) (re - 2)).length + (SG (N - re + 1) (N - re + 1 - c)).length +
        (SG c (c - 1)).length + (SG 1 1).length := by
    conv_lhs =>
      rw [show SG N N = SG N (1 + ((re - 2) + ((N - re + 1 - c) + ((c - 1) + 1)))) by
        rw [← hN_split]]
    rw [SG_split_len, SG_split_len, SG_split_len, SG_split_len, h1, h2, h3]
    omega
  set T5 := [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> rest
  obtain ⟨B2, d2, R1, S1, hI2, hd2, hl2, hv2, C1⟩ :=
    first2 e Z X l0 (SG (N - 1) (re - 2) +> SG (N - re + 1) (N - re + 1 - c) +> SG c (c - 1) +>
      SG 1 1 +> T5)
      he hXZ hZ hI hXv (by rw [← hN]; exact hg) (by rw [← hN]; exact hsm)
  rw [← hN] at S1 hl2 C1
  obtain ⟨B3, d3, R2, S2, hI3, hd3, hl3, hv3, C2⟩ :=
    phaseA (X ++ [D1]) N hL (re - 2) 2 (l0 <~ (([1] : zF) ^ R1)) B2 d2
      (SG (N - re + 1) (N - re + 1 - c) +> SG c (c - 1) +> SG 1 1 +> T5)
      (by omega) (by simp; omega) hg hI2 hd2 hl2 hv2
  have hN2 : N - 2 + 1 = N - 1 := by omega
  have hre2 : 2 + (re - 2) = re := by omega
  rw [hN2] at S2 C2
  rw [hre2] at S2 hl3 hv3 C2
  obtain ⟨R3, S3, C3⟩ := hmid B3 d3 (l0 <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2))
    (SG c (c - 1) +> SG 1 1 +> T5) hI3 hd3 hl3 hv3
  obtain ⟨R4, S4, C4⟩ := phaseB P hP (c - 1) 0 c
    (l0 <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2) <~ (([1] : zF) ^ R3)) (SG 1 1 +> T5) (by omega)
  have hc_sub : c - (c - 1) = 1 := by omega
  have hc_add : 0 + (c - 1) = c - 2 + 1 := by omega
  rw [hc_sub, hc_add, zm, List.append_nil] at S4 C4
  refine ⟨3 + R4 + R3 + R2 + R1, ?_, ?_⟩
  · rw [Etape T5]
    follow S1
    follow S2
    follow S3
    follow S4
    follow (s3_end P (c - 2) (l0 <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2) <~ (([1] : zF) ^ R3) <~
      (([1] : zF) ^ R4)) rest hP)
    rw [ones3_eq, ones_sides, ones_sides, ones_sides, ones_sides]
  · rw [Elen, SG11]
    cz_all; omega

def LrE (p : ℕ) : List dg := [D0, D1] ++ List.replicate p Dm
def LrO (p : ℕ) : List dg := [D2] ++ List.replicate p Dm

omit S in
theorem lv_dms (p : ℕ) : lv (List.replicate p Dm) = 1 := by
  rw [← List.append_nil (List.replicate p Dm), lv_dm]; rfl

omit S in
theorem lv_LrO (p : ℕ) : lv (LrO p) = 9 * (4 : ℤ) ^ p + 1 := by
  unfold LrO
  rw [lv_app, List.length_replicate, lv_dms]
  have h10 : lv [D2] = 10 := rfl
  rw [h10]; ring

omit S in
theorem shift_rel (Y : List dg) (c : ℕ) :
    lv ((Y ++ List.replicate c D2 ++ [D3]) ++ [D0]) =
      lv (Y ++ List.replicate (c + 1) D2 ++ [D3]) + 3 := by
  rw [lv_zero, lv_X2s3 Y c, lv_X2s3 Y (c + 1), pow4_S (c + 1)]; ring

omit S in
theorem lv_gw (Lr : List dg) (r : ℕ) (hr : 2 ≤ r) :
    lv (gw ((Lr ++ [D1]) ++ [D1]) r) = (16 * lv Lr + 17) * (4 : ℤ) ^ (r - 1) + 1 := by
  unfold gw
  rw [lv_X2s3, show r - 2 + 1 = r - 1 by omega, lv_snoc, lv_snoc]
  dsimp only [dv]; ring

omit S in
theorem gw_eq (Lr : List dg) (r : ℕ) :
    gw ((Lr ++ [D1]) ++ [D1]) r = Lr ++ [D1, D1] ++ List.replicate (r - 2) D2 ++ [D3] := by
  unfold gw; simp [List.append_assoc]

omit S in
theorem scan_dms1 (p : ℕ) : scan true (List.replicate p Dm) = some true := by
  induction p with
  | zero => rfl
  | succ p ih => exact ih

omit S in
theorem scan_dm_true (s : Bool) (a : ℕ) (Y : List dg) :
    scan s (List.replicate (a + 1) Dm ++ Y) = scan true Y := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih => exact ih true

omit S in
theorem zm_pred (R : ℕ) (h : 1 ≤ R) : zm R = zm (R - 1) ++ [D0, Dm] := by
  rw [zm_snoc]; congr 1; omega

theorem conv (A : List dg) (z : dg) (p q a n : ℕ) (B : List dg) (d : dg) (l0 tail : side)
    (hAz : (A = [D0] ∧ z = D1) ∨ (A = [] ∧ z = D2)) (hq : p + 9 ≤ q) (ha : a ≤ 1)
    (hI : Inv B d) (_hd : d ≠ Dm) (hl : B.length = q + A.length + p + 2 + a) (hn : n = B.length + 1)
    (hv : lv (B ++ [d]) = lv (gw (((A ++ [z] ++ List.replicate p Dm) ++ [D1]) ++ [D1]) q)) :
    Run l0 TLone (zm q ++ B) d ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ n - 1))) +> tail))
      (zm q ++ [D0] ++ List.replicate a Dm ++ A ++ [z] ++ List.replicate p Dm ++ [D1, D1] ++
        List.replicate (q - 1) D2) D3 tail
      (6 + 2 * (4 ^ n - 1)) := by
  subst hn
  have EL : lv (A ++ [z] ++ List.replicate p Dm) = (lv (A ++ [z]) - 1) * (4 : ℤ) ^ p + 1 := by
    have hassoc : A ++ [z] ++ List.replicate p Dm = (A ++ [z]) ++ List.replicate p Dm := by
      simp [List.append_assoc]
    rw [hassoc, lv_app (A ++ [z]), List.length_replicate, lv_dms]
  set C := [D1, D1] ++ List.replicate (q - 1) D2
  have G : lv (A ++ [z] ++ List.replicate p Dm ++ C ++ [D3]) =
      (16 * lv (A ++ [z] ++ List.replicate p Dm) + 17) * (4 : ℤ) ^ q + 1 := by
    have hassoc : A ++ [z] ++ List.replicate p Dm ++ C ++ [D3] =
        ((A ++ [z] ++ List.replicate p Dm) ++ [D1, D1]) ++ List.replicate (q - 1) D2 ++ [D3] := by
      unfold C; simp [List.append_assoc]
    rw [hassoc, lv_X2s3, lv_app (A ++ [z] ++ List.replicate p Dm) [D1, D1], show q - 1 + 1 = q by
      omega]
    have h4 : (4 : ℤ) ^ ([D1, D1] : List dg).length = 16 := rfl
    rw [lv11, h4]; ring
  have EC : lv (C ++ [D3]) = 33 * (4 : ℤ) ^ q + 1 := by
    unfold C
    rw [lv_X2s3 [D1, D1] (q - 1), show q - 1 + 1 = q by omega, lv11]; ring
  have LC : C.length = q + 1 := by unfold C; simp; omega
  rw [lv_gw _ q (by omega), EL] at hv
  rw [EL] at G
  have EU : (4 : ℤ) ^ (q - 1) * 4 = (4 : ℤ) ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow4_S (q - 1)]
    ring
  have HA := pow4_ge p
  have HU := pow4_ge q
  have HV1 : (4 : ℤ) ^ q ≤ (4 : ℤ) ^ (p + q) := pow4_mono q (p + q) (by omega)
  have HV2 : (4 : ℤ) ^ p ≤ (4 : ℤ) ^ (p + q) := pow4_mono p (p + q) (by omega)
  have HV_mul : (4 : ℤ) ^ p * (4 : ℤ) ^ q = (4 : ℤ) ^ (p + q) := (pow4_add p q).symm
  have E2 : (4 : ℤ) ^ (B.length + 1) = (4 : ℤ) ^ (A.length + a + 3) * (4 : ℤ) ^ (p + q) := by
    rw [hl, show q + A.length + p + 2 + a + 1 = (A.length + a + 3) + (p + q) by omega, pow4_add]
  have HK_mono : (4 : ℤ) ^ (A.length + 3 + (p + q)) ≤ (4 : ℤ) ^ (B.length + 1) := by
    rw [hl]; exact pow4_mono _ _ (by omega)
  have Hv' : 4 * lv (B ++ [d]) =
    16 * (lv (A ++ [z]) - 1) * (4 : ℤ) ^ (p + q) + 33 * (4 : ℤ) ^ q + 4 := by
    calc 4 * lv (B ++ [d])
      _ = 4 * ((16 * ((lv (A ++ [z]) - 1) * (4 : ℤ) ^ p + 1) + 17) * (4 : ℤ) ^ (q - 1) + 1) := by
        rw [hv]
      _ =
        16 * (lv (A ++
          [z]) - 1) * (4 : ℤ) ^ p * ((4 : ℤ) ^ (q - 1) * 4) + 33 * ((4 : ℤ) ^ (q - 1) * 4) + 4 := by
            ring
      _ = 16 * (lv (A ++ [z]) - 1) * ((4 : ℤ) ^ p * (4 : ℤ) ^ q) + 33 * (4 : ℤ) ^ q + 4 := by
        rw [EU]; ring
      _ = 16 * (lv (A ++ [z]) - 1) * (4 : ℤ) ^ (p + q) + 33 * (4 : ℤ) ^ q + 4 := by rw [HV_mul]
  have G_eq : lv (A ++ [z] ++ List.replicate p Dm ++ C ++ [D3]) =
      16 * (lv (A ++ [z]) - 1) * (4 : ℤ) ^ (p + q) + 33 * (4 : ℤ) ^ q + 1 := by
    calc lv (A ++ [z] ++ List.replicate p Dm ++ C ++ [D3])
      _ = (16 * ((lv (A ++ [z]) - 1) * (4 : ℤ) ^ p + 1) + 17) * (4 : ℤ) ^ q + 1 := G
      _ = 16 * (lv (A ++ [z]) - 1) * ((4 : ℤ) ^ p * (4 : ℤ) ^ q) + 33 * (4 : ℤ) ^ q + 1 := by ring
      _ = 16 * (lv (A ++ [z]) - 1) * (4 : ℤ) ^ (p + q) + 33 * (4 : ℤ) ^ q + 1 := by rw [HV_mul]
  have HKV : (lv (A ++ [z]) = 19 ∧ 256 * (4 : ℤ) ^ (p + q) ≤ (4 : ℤ) ^ (B.length + 1)) ∨
      (lv (A ++ [z]) = 10 ∧ 64 * (4 : ℤ) ^ (p + q) ≤ (4 : ℤ) ^ (B.length + 1)) := by
    rcases hAz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      refine ⟨rfl, ?_⟩
      dsimp only [List.length_singleton] at HK_mono
      rw [pow4_add 4 (p + q)] at HK_mono
      have : (4 : ℤ) ^ 4 = 256 := rfl
      omega
    · right
      refine ⟨rfl, ?_⟩
      dsimp only [List.length_nil, Nat.zero_add] at HK_mono
      rw [pow4_add 3 (p + q)] at HK_mono
      have : (4 : ℤ) ^ 3 = 64 := rfl
      omega
  obtain ⟨B4, E4, hI4, hl4, hv4⟩ := pa_conv B d hI (by rcases HKV with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    { rw [e1] at Hv'; omega })
  have FA : ∀ w ∈ A ++ [z], pos012 w := by
    intro w hw
    rcases hAz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · simp only [List.nil_append, List.mem_singleton] at hw
      subst hw
      exact Or.inr (Or.inr rfl)
  have FC : ∀ w ∈ C, pos012 w := by
    intro w hw
    unfold C at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rw [List.mem_singleton] at hw; subst hw; exact Or.inr (Or.inl rfl)
    · exact pos012_repeat2 (q - 1) w hw
  have G' : lv (A ++ [z] ++ List.replicate p Dm ++ C ++ [D3]) + 3 = lv (B4 ++ [D0]) := by omega
  have Gb : lv (B4 ++ [D0]) + 5 ≤ 3 * (4 : ℤ) ^ (B4.length + 1) := by
    rw [hl4]; rcases HKV with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> { rw [e1] at Hv'; omega }
  have Gm : 6 * (B4.length : ℤ) + 12 + lv (C ++ [D3]) ≤ lv (A ++ [z] ++ List.replicate p Dm ++
    C ++ [D3]) := by
    have hlenA : A.length ≤ 1 := by rcases hAz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    rw [hl4, hl]; rcases HKV with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> { rw [e1] at G_eq; omega }
  have X : ∃ Rm,
      ((RecT l0 TLone (zm q ++ [Dm] ++ B4) D0 ((([0] : zF) ^ (2 * (4 ^ (B4.length + 1) - 1))) +>
        tail)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ Rm)) TLone (zm q ++ [sc Dm] ++ List.replicate a Dm ++ A ++
          [z] ++ List.replicate p Dm ++ C) D3 tail)) ∧
      Rm + cls ((zm q ++ [sc Dm] ++ List.replicate a Dm ++ A ++ [z] ++ List.replicate p Dm ++ C) ++
        [D3]) =
        cls ((zm q ++ [Dm] ++ B4) ++ [D0]) + 2 * (4 ^ (B4.length + 1) - 1) := by
    cases p with
    | zero =>
      have hc_pos : ∀ w ∈ A ++ [z] ++ C, pos012 w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact FA w hw
        · exact FC w hw
      obtain ⟨Rm, Sm, Cm⟩ := xstep_auto (zm q) Dm B4 D0 (A ++ [z] ++ C) D3 l0 tail (count3_zm q)
        (Or.inl rfl) hI4 (by decide) (by omega) hc_pos (by decide)
        (by simp [LC, hl4, hl]; omega)
        (by simpa [List.replicate, List.append_assoc] using G')
        Gb
        (by
          have Gm0 : 6 * (B4.length : ℤ) + 12 + lv (C ++ [D3]) ≤ lv ((A ++ [z] ++ C) ++ [D3]) := by
            simpa [List.replicate, List.append_assoc] using Gm
          omega)
      have hsub : B4.length - (A ++ [z] ++ C).length = a := by simp [LC, hl4, hl]; omega
      rw [hsub] at Sm Cm
      refine ⟨Rm, ?_, ?_⟩
      · simpa [List.replicate, List.append_assoc] using Sm
      · simpa [List.replicate, List.append_assoc] using Cm
    | succ p' =>
      have hA_pos : ∀ w ∈ A, pos012 w := fun w hw => FA w (List.mem_append_left _ hw)
      have hz_pos : z = D1 ∨ z = D2 := by
        rcases hAz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      exact xpat_auto (zm q) Dm B4 D0 a A z (p' + 1) C D3 l0 tail (count3_zm q)
        (Or.inl rfl) hI4 (by decide) (by omega) hA_pos hz_pos FC (by decide)
        (by omega) (by omega) (by simp [LC, hl4, hl]; omega) G' Gb Gm (by omega)
  obtain ⟨Rm, Sm, Cm⟩ := X
  refine ⟨Rm, ?_, ?_⟩
  · follow (recT_absorb l0 TLone (zm q ++ B) d ((([0] : zF) ^ (2 * (4 ^ (B.length + 1) - 1))) +>
      tail))
    have hassoc : (zm q ++ B) ++ [d] = zm q ++ [Dm] ++ B4 := by
      rw [List.append_assoc, E4]; simp [List.append_assoc]
    rw [hassoc, ← hl4]
    follow Sm
    dsimp only [sc]
    unfold C
    simp only [List.append_assoc]
    rfl
  · have EC4 : cls (B ++ [d]) = cls (Dm :: B4) := by rw [E4]
    rw [hl4] at Cm
    unfold C at Cm
    cz_all; omega

omit S in
theorem inv_restart (a : ℕ) (Lr : List dg) (ha : 1 ≤ a) (h : scan true Lr = some true) :
    Inv (List.replicate a Dm ++ Lr ++ [D2]) D2 := by
  unfold Inv ok
  dsimp only [lowc]
  rcases a with _ | a
  · omega
  · have hassoc : (List.replicate (a + 1) Dm ++ Lr ++ [D2]) ++ [D3] =
        List.replicate (a + 1) Dm ++ (Lr ++ [D2, D3]) := by simp [List.append_assoc]
    rw [hassoc, scan_dm_true, scan_app, h]
    decide

omit S in
theorem lv_restart_rel (Lr : List dg) : lv ((Lr ++ [D1]) ++ [D2]) =
    lv ((Lr ++ [D2]) ++ [D2]) - 12 := by
  rw [lv_snoc, lv_snoc, lv_snoc, lv_snoc]; dsimp only [dv]; ring

omit S in
theorem scan_LrO (p : ℕ) : scan true (LrO p) = some true := by
  unfold LrO; dsimp only [List.cons_append, List.nil_append, scan]; exact scan_dms1 p

theorem s3_Oodd (t R : ℕ) (l0 rest : side)
    (hR : 2 * t + 11 ≤ R) (hN : ((2 * R + 2 * t + 3 : ℕ) : ℤ) ≤ 36 * (4 : ℤ) ^ (2 * t + 1)) :
    S3run l0 (List.replicate (2 * R + 1) Dm ++ LrO (2 * t + 1) ++ [D2]) (2 * R + 2 * t + 3)
      ((zm R ++ [D0, D2] ++ zm t ++ [D0] ++ [D2, Dm, Dm]) ++ zm (R + t - 2) ++ [D0]) rest := by
  set p := 2 * t + 1
  set N := 2 * R + 2 * t + 3
  have LZ : (LrO p ++ [D2]).length = p + 2 := by unfold LrO; simp
  have HlX : (LrO p ++ [D1]).length = (LrO p ++ [D2]).length := by simp
  have EL := lv_LrO p
  have HA := pow4_ge1 p
  have EX2 : lv ((LrO p ++ [D1]) ++ [D2]) = 144 * (4 : ℤ) ^ p + 34 := by
    rw [lv_snoc, lv_snoc, EL]; dsimp only [dv]; ring
  have EG2 : lv (gw ((LrO p ++ [D1]) ++ [D1]) 2) = 576 * (4 : ℤ) ^ p + 133 := by
    rw [lv_gw _ 2 (by omega), EL]; dsimp; ring
  have PN : 4096 * (4 : ℤ) ^ p ≤ (4 : ℤ) ^ (N - 1) := by
    have hmono := pow4_mono (p + 6) (N - 1) (by omega)
    rw [pow4_add p 6] at hmono
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R + 1) Dm ++ LrO p ++ [D2] =
      List.replicate (2 * R + 1) Dm ++ (LrO p ++ [D2]) := by simp [List.append_assoc]
  rw [hassoc_in]
  apply s3_skel (2 * R + 1) (LrO p ++ [D2]) (LrO p ++ [D1]) N R (R + t)
    (zm R ++ [D0, D2] ++ zm t ++ [D0] ++ [D2, Dm, Dm]) l0 rest
    (by omega) HlX (by omega) (by omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R) (LrO p) (by omega) (scan_LrO p))
    (lv_restart_rel (LrO p))
    (by
      rw [List.append_assoc, scan_app]
      have hsc : scan false (LrO p) = some true := by
        unfold LrO p
        rw [List.replicate_succ]
        dsimp only [List.cons_append, List.nil_append, scan]
        exact scan_dms1 (2 * t)
      rw [hsc]; rfl)
    (by omega) (by rw [HlX, LZ]; omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : N - R + 1 = R + 2 * t + 4 := by omega
  have h2 : R + 2 * t + 4 - (R + t) = t + 4 := by omega
  rw [h1, h2]
  have CL : (SG (R + 2 * t + 4) (t + 4)).length =
      6 + 2 * (4 ^ (R + 2 * t + 4) - 1) +
        ((SG (2 * t + (R - 1) + 4) (t + 1)).length + (SG (R + t + 2) 2).length) := by
    rw [show t + 4 = (t + 1 + 2) + 1 by omega, SG_len, SG_split_len _ (t + 1) 2]
    rw [show R + 2 * t + 4 - 1 = 2 * t + (R - 1) + 4 by omega]
    rw [show 2 * t + (R - 1) + 4 - (t + 1) = R + t + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [] D2 (2 * t + 1) R 0 (R + 2 * t + 4) B d l0'
    (SG (R + 2 * t + 3) (t + 1) +> SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)
    (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have HQ0 : count3 (zm R ++ [D0, D2]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R3, S3, C3⟩ := tinner (zm R ++ [D0, D2]) HQ0 t 0 (R - 1)
    (l0' <~ (([1] : zF) ^ R1)) (SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)
    (by have := pow4_ge (R - 1 + 1); omega)
  have HQ1 : count3 ((zm R ++ [D0, D2]) ++ zm (0 + t) ++ [D0]) = 0 := by
    simp [count3_app, count3_zm, count3]
  obtain ⟨R4, S4, C4⟩ := ttail ((zm R ++ [D0, D2]) ++ zm (0 + t) ++ [D0]) D1 (R + t)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R3)) tail HQ1
    (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R3 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 2 * t + 4) (t + 4) +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +>
          (SG (R + 2 * t + 3) (t + 1) +> SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)) := by
      rw [show t + 4 = (t + 1 + 2) + 1 by omega, SG_S]
      rw [show R + 2 * t + 4 - 1 = R + 2 * t + 3 by omega]
      rw [SG_split _ (t + 1) 2]
    rw [hSG_init]
    follow S1
    have hw3 : zm R ++ [D0] ++ List.replicate 0 Dm ++ [] ++ [D2] ++ List.replicate (2 * t + 1) Dm ++
      [D1, D1] ++ List.replicate (R - 1) D2 =
        (zm R ++ [D0, D2]) ++ zm 0 ++ List.replicate (2 * t + 1) Dm ++ [D1, D1] ++
          List.replicate (R - 1) D2 := by
      simp [zm, List.replicate, List.append_assoc]
    have hSG3 : SG (R + 2 * t + 3) (t + 1) = SG (2 * t + (R - 1) + 4) (t + 1) := by congr 1; omega
    rw [hw3, hSG3]
    follow S3
    have hw4 : (zm R ++ [D0, D2]) ++ zm (0 + t) ++ [D0] ++ [D1, D1] ++
      List.replicate (R - 1 + (t + 1)) D2 =
        ((zm R ++ [D0, D2]) ++ zm (0 + t) ++ [D0]) ++ [D1] ++ [D1] ++ List.replicate (R + t) D2 :=
          by
      rw [show R - 1 + (t + 1) = R + t by omega]; simp [List.append_assoc]
    have hSG4 : SG (R + 2 * t + 3 - (t + 1)) 2 = SG (R + t + 2) 2 := by congr 1; omega
    rw [hw4, hSG4]
    follow S4
    dsimp only [sc]; rw [Nat.zero_add]
    rw [ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]; rw [show R - 1 + (t + 1) = R + t by omega] at C3
    cz_all; omega

theorem ee_b (p R : ℕ) (l0 tail : side) (hR : p + 11 ≤ R) :
    Run l0 TLone (zm R ++ [D0] ++ LrE p ++ [D1, D1] ++ List.replicate (R - 1) D2) D3
      ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + p + 3) - 1))) +> tail))
      (zm R ++ [D0, D0, D2] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate R D2) D3 tail
      (6 + 2 * (4 ^ (R + p + 3) - 1)) := by
  set B := List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 1) D2 ++ [D3]
  have LB : B.length = p + R + 2 := by unfold B; simp; omega
  have HU := pow4_ge R
  have EB : lv (B ++ [D0]) = 132 * (4 : ℤ) ^ R + 4 := by
    unfold B
    have hassoc : (List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 1) D2 ++ [D3]) ++ [D0] =
        List.replicate p Dm ++ (([D1, D1] ++ List.replicate (R - 1) D2 ++ [D3]) ++ [D0]) := by
          simp [List.append_assoc]
    rw [hassoc, lv_dm, shift_rel, lv_X2s3 [D1, D1] (R - 1 + 1), show R - 1 + 1 + 1 = R + 1 by
      omega, pow4_S R, lv11]
    ring
  have EC : lv (([D1, D1] ++ List.replicate R D2) ++ [D3]) = 132 * (4 : ℤ) ^ R + 1 := by
    rw [lv_X2s3 [D1, D1] R, pow4_S R, lv11]; ring
  have E2 : 64 * (4 : ℤ) ^ R ≤ (4 : ℤ) ^ (B.length + 1) := by
    rw [LB, show p + R + 2 + 1 = 3 + (p + R) by omega, pow4_add 3 (p + R)]
    have h64 : (4 : ℤ) ^ 3 = 64 := rfl
    have hmono := pow4_mono R (p + R) (by omega)
    omega
  have HQ : count3 (zm R ++ [D0, D0]) = 0 := by rw [count3_app, count3_zm]; rfl
  have FC : ∀ w ∈ [D1, D1] ++ List.replicate R D2, pos012 w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rw [List.mem_singleton] at hw; subst hw; exact Or.inr (Or.inl rfl)
    · exact pos012_repeat2 R w hw
  obtain ⟨Rm, Sm, Cm⟩ :=
    xstep_auto (zm R ++ [D0, D0]) D1 B D0 ([D1, D1] ++ List.replicate R D2) D3 l0 tail HQ
    (Or.inr (Or.inr rfl)) (inv_tail p (R - 1)) (by decide) (by omega) FC (by decide)
    (by simp [LB]) (by omega) (by omega) (by rw [EC, LB]; omega)
  have hsub : B.length - ([D1, D1] ++ List.replicate R D2).length = p := by simp [LB]
  rw [hsub] at Sm Cm
  refine ⟨Rm, ?_, ?_⟩
  · follow (recT_absorb l0 TLone (zm R ++ [D0] ++ LrE p ++ [D1, D1] ++ List.replicate (R - 1) D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (R + p + 3) - 1))) +> tail))
    have hassoc : (zm R ++ [D0] ++ LrE p ++ [D1, D1] ++ List.replicate (R - 1) D2) ++ [D3] =
        (zm R ++ [D0, D0]) ++ [D1] ++ B := by
      unfold B LrE; simp [List.append_assoc]
    have hlenB : R + p + 3 = B.length + 1 := by rw [LB]; omega
    rw [hassoc, hlenB]
    follow Sm
    dsimp only [sc]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have hlenB : B.length + 1 = R + p + 3 := by rw [LB]; omega
    rw [hlenB] at Cm
    unfold B at Cm
    unfold LrE
    cz_all; omega

omit S in
theorem inv_O (p c : ℕ) : Inv ([D2] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate c D2 ++
    [D3]) D0 := by
  have H := inv_tail p c
  unfold Inv ok at H ⊢
  dsimp only [List.cons_append, List.nil_append, scan] at H ⊢
  exact H

theorem oe_a (p R : ℕ) (l0 tail : side) (hR : p + 11 ≤ R) :
    Run l0 TLone (zm R ++ LrO p ++ [D1, D1] ++ List.replicate (R - 2) D2) D3
      ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + p + 2) - 1))) +> tail))
      (zm (R - 1) ++ [D0, D0] ++ List.replicate (p + 1) Dm ++ [D1, D1] ++
        List.replicate (R - 1) D2) D3 tail
      (6 + 2 * (4 ^ (R + p + 2) - 1)) := by
  set B := [D2] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3]
  have LB : B.length = R + p + 2 := by unfold B; simp; omega
  have HA := pow4_ge1 p
  have HW := pow4_ge R
  have AW : (4 : ℤ) ^ R ≤ (4 : ℤ) ^ (p + R) := pow4_mono R (p + R) (by omega)
  have EB : lv (B ++ [D0]) = 144 * (4 : ℤ) ^ (p + R) + 33 * (4 : ℤ) ^ R + 4 := by
    unfold B
    rw [lv_zero]
    have hgw : [D2] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3] =
        gw ((LrO p ++ [D1]) ++ [D1]) R := by
      rw [gw_eq]; unfold LrO; simp [List.append_assoc]
    rw [hgw, lv_gw _ R (by omega), lv_LrO]
    have E : 4 * (4 : ℤ) ^ (R - 1) = (4 : ℤ) ^ R := by
      conv_rhs => rw [show R = (R - 1) + 1 by omega, pow4_S (R - 1)]
    calc 4 * ((16 * (9 * (4 : ℤ) ^ p + 1) + 17) * (4 : ℤ) ^ (R - 1) + 1)
      _ = (144 * (4 : ℤ) ^ p + 33) * (4 * (4 : ℤ) ^ (R - 1)) + 4 := by ring
      _ = 144 * ((4 : ℤ) ^ p * (4 : ℤ) ^ R) + 33 * (4 : ℤ) ^ R + 4 := by rw [E]; ring
      _ = 144 * (4 : ℤ) ^ (p + R) + 33 * (4 : ℤ) ^ R + 4 := by rw [← pow4_add p R]
  have EC : lv (([D1, D1] ++ List.replicate (R - 1) D2) ++ [D3]) = 33 * (4 : ℤ) ^ R + 1 := by
    rw [lv_X2s3 [D1, D1] (R - 1), show R - 1 + 1 = R by omega, lv11]; ring
  have E2 : (4 : ℤ) ^ (B.length + 1) = 64 * (4 : ℤ) ^ (p + R) := by
    rw [LB, show R + p + 2 + 1 = 3 + (p + R) by omega, pow4_add 3 (p + R)]
    have : (4 : ℤ) ^ 3 = 64 := rfl
    rw [this]
  have E2' : (4 : ℤ) ^ (R + p + 2) = 16 * (4 : ℤ) ^ (p + R) := by
    rw [show R + p + 2 = 2 + (p + R) by omega, pow4_add 2 (p + R)]
    have : (4 : ℤ) ^ 2 = 16 := rfl
    rw [this]
  have HQ : count3 (zm (R - 1) ++ [D0]) = 0 := by rw [count3_app, count3_zm]; rfl
  have FC : ∀ w ∈ [D1, D1] ++ List.replicate (R - 1) D2, pos012 w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rw [List.mem_singleton] at hw; subst hw; exact Or.inr (Or.inl rfl)
    · exact pos012_repeat2 (R - 1) w hw
  obtain ⟨Rm, Sm, Cm⟩ :=
    xstep (zm (R - 1) ++ [D0]) Dm B D0 ([D1, D1] ++ List.replicate (R - 1) D2) D3
    (4 ^ (R + p + 2) - 1) l0 tail HQ (Or.inl rfl) (inv_O p (R - 2)) (by decide) (by omega)
    FC (by decide) (by simp [LB]; omega) (by omega)
    (by rw [EC, EB, E2, pow4_nat, E2']; ring)
    (by rw [EC, LB]; omega) (by omega)
  have hsub : B.length - ([D1, D1] ++ List.replicate (R - 1) D2).length = p + 1 := by
    simp [LB]; omega
  rw [hsub] at Sm Cm
  refine ⟨Rm, ?_, ?_⟩
  · follow (recT_absorb l0 TLone (zm R ++ LrO p ++ [D1, D1] ++ List.replicate (R - 2) D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (R + p + 2) - 1))) +> tail))
    have hassoc : (zm R ++ LrO p ++ [D1, D1] ++ List.replicate (R - 2) D2) ++ [D3] =
        (zm (R - 1) ++ [D0]) ++ [Dm] ++ B := by
      unfold B LrO; rw [zm_pred R (by omega)]; simp [List.append_assoc]
    rw [hassoc]
    follow Sm
    dsimp only [sc]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · unfold B at Cm
    unfold LrO
    cz_all; omega

def Glued (K : ℕ → ℕ →
    List ℕ) (l0 : side) (ws : List dg) (N x : ℕ) (W1 : List dg) (T : side) : Prop :=
  ∃ Rt,
    ((lstack (D2 :: ws.reverse) (base (TDig D2) l0) <~ [0, 0] <~ [0, 1, 1, 1] <⟪S.SA⟫
      [0, 0, 0] +> S3B (K N x) +> [0, 0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +>
        T) ==>*
      (RecT (l0 <~ (([1] : zF) ^ Rt)) TLone (W1 ++ [Dm, Dm, D3, Dm, D3, D0]) D0 T)) ∧
    Rt + cls ((W1 ++ [Dm, Dm, D3, Dm, D3, D0]) ++ [D0]) =
      cls (ws ++ [D2]) + (S3B (K N x)).length + 28

omit S in
theorem S3B_len (K : ℕ → ℕ → List ℕ)
    (K1 : ∀ x : ℕ, K 1 x = [x + 12])
    (KS_eq : ∀ N x : ℕ, 1 ≤ N →
      K (N + 1) x = K N (2 * 4 ^ (N + 1) - 3 * (N + 1) - 8) ++ [x + 3 * (N + 1) + 9]) :
    ∀ (N x : ℕ), 1 ≤ N → (S3B (K N x)).length + 6 = x + 3 * N + 9 + (SG N N).length := by
  intro N
  induction N with
  | zero => intro x hN; omega
  | succ N ih =>
    intro x _
    cases N with
    | zero =>
      change (S3B (K 1 x)).length + 6 = x + 3 * 1 + 9 + (SG 1 1).length
      rw [K1]
      simp only [S3B, List.nil_append, List.length_append, lz_len, List.length_cons,
        List.length_nil, SG11]
    | succ N =>
      change (S3B (K (N + 1 + 1) x)).length + 6 = x + 3 * (N + 2) + 9 + (SG (N + 2) (N + 2)).length
      rw [KS_eq (N + 1) x (by omega), S3B_app, List.length_append]
      simp only [S3B, List.nil_append, List.length_append, lz_len, List.length_cons,
        List.length_nil]
      rw [SG_len (N + 2) (N + 1)]
      have hsub : N + 2 - 1 = N + 1 := rfl
      rw [hsub]
      have ih' := ih (2 * 4 ^ (N + 1 + 1) - 3 * (N + 1 + 1) - 8) (by omega)
      have hlin := pow4_ge_lin N
      simp only [show N + 1 + 1 = N + 2 from rfl] at ih' ⊢
      omega

omit S in
theorem zeros6_eq (R : side) : [0, 0, 0, 0, 0, 0] +> R = (([0] : zF) ^ 6) +> R := rfl

theorem glue_cfg_eq (X R : side) :
    (X <~ [0, 1, 1, 1] <⟪S.SA⟫ [0, 0, 0] +> (([0] : zF) ^ 6) +> R) =
      (X <~ [1, 1, 1] ⟪S.SA⟫> (([0] : zF) ^ 10) +> R) := by
  simp only [pow_succ_list, pow_zero_list, List.singleton_append,
    listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
      Turing.ListBlank.tail_cons]

theorem glue (K : ℕ → ℕ → List ℕ)
    (K1 : ∀ x : ℕ, K 1 x = [x + 12])
    (KS_eq : ∀ N x : ℕ, 1 ≤ N →
      K (N + 1) x = K N (2 * 4 ^ (N + 1) - 3 * (N + 1) - 8) ++ [x + 3 * (N + 1) + 9])
    (ws W' : List dg) (N x : ℕ) (W1 : List dg) (l0 T : side)
    (ht : toks (W' ++ [Dm]) = 2 :: (toks ws ++ [3]))
    (h3 : count3 W' = 0) (hN : 1 ≤ N)
    (hx : x + 3 * N + 3 = 2 * (4 ^ (N + 1) - 4))
    (hS3 : S3run (l0 <~ (([1] : zF) ^ 9)) (W' ++ [D2]) N W1 T) :
    Glued K l0 ws N x W1 T := by
  obtain ⟨Rt, S3, C3⟩ := hS3
  have LS := S3B_len K K1 KS_eq N x hN
  have EC := cls_lone W' ws ht
  refine ⟨Rt + 9, ?_, ?_⟩
  · rw [zeros6_eq, S3B_SG K K1 KS_eq N x _ hN]
    have hsplit : x + 3 * N + 9 = 6 + (x + 3 * N + 3) := by omega
    rw [hsplit, zeros_split, hx, lone_reading ws (W' ++ [Dm]) l0 ht, glue_cfg_eq]
    follow (restart W' l0 _ h3)
    follow S3
    rw [ones_sides]
  · cz_all; omega

omit S in
theorem ones4 (l : side) (a b c d : ℕ) :
    l <~ (([1] : zF) ^ a) <~ (([1] : zF) ^ b) <~ (([1] : zF) ^ c) <~ (([1] : zF) ^ d) =
      l <~ (([1] : zF) ^ (a + b + c + d)) := by
  rw [ones_join, ones_join, ones_join]; congr 2; omega

omit S in
theorem KS1 (x : ℕ) : KS 1 x = [x + 12] := rfl

omit S in
theorem KSs (N x : ℕ) (hN : 1 ≤ N) :
    KS (N + 1) x = KS N (2 * 4 ^ (N + 1) - 3 * (N + 1) - 8) ++ [x + 3 * (N + 1) + 9] := by
  rcases N with _ | N
  · omega
  · rfl

omit S in
theorem KS_nn (N x : ℕ) (hN : 1 ≤ N) : KS N x ≠ [] := by
  rcases N with _ | _ | N
  · omega
  · simp [KS]
  · dsimp only [KS]; exact app_cons_nn _ _ _

omit S in
theorem SG_Z2 (N : ℕ) (hN : 1 ≤ N) : (SG N N).length + 4 = Z2 N + 4 * N := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => rfl
    | succ N =>
      rw [SG_len (N + 2) (N + 1)]
      have hsub : N + 2 - 1 = N + 1 := rfl
      rw [hsub]
      have ih' := ih (by omega)
      change (6 + 2 * (4 ^ (N + 2) - 1) + (SG (N + 1) (N + 1)).length) + 4 =
        (2 * 4 ^ (N + 2) + Z2 (N + 1)) + 4 * (N + 2)
      have hp := pow4_pos (N + 2)
      omega

def LevD (m E : ℕ) (W : List dg) (d : dg) (N R : ℕ) : Prop :=
  Inv W d ∧ d ≠ Dm ∧ sv false (W ++ [d]) = true ∧ W.length = m - 2 ∧
  3 * wv (W ++ [d]) ≤ (4 : ℤ) ^ (m - 1) ∧ R + 10 + cls (W ++ [d]) = N + E ∧
  ∀ r : side, (z0inf ⟪A⟫> (([0] : zF) ^ N) +> r) ==>*
    (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d r)

def Next (m E : ℕ) (W : List dg) (d : dg) (N R : ℕ) : Prop :=
  ∃ W' N' R', LevD m E W' S.ML N' R' ∧
    ∀ r : side, (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d ((([0] : zF) ^ (N' - N)) +> r)) ==>+
      (RecT (z0inf <~ (([1] : zF) ^ R')) (TDig D2) W' S.ML r)

omit S in
theorem OVT_split (X : side) : OVT +> X = [0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> X :=
    rfl

omit S in
theorem S2L_eq (l0 : side) (tp : top) (ws : List dg) (d0 : dg) :
    S2L l0 tp ws d0 =
      (lstack (d0 :: ws.reverse) (base tp l0) <~ [0, 0] <~ [0, 1, 1, 1]) <~ [1, 1] := rfl

theorem level_step (m E q I c ex k2 : ℕ) (REM : zF) (D WX W1 : List dg) (dl : dg)
    (Hm3 : 3 * E = 8 * m + 5)
    (Hq : 3 * q + 1 = 2 * m)
    (Hm : 17 ≤ m)
    (Hc : c = 3 * m - 1)
    (HF : ∀ (l : side) (n : ℕ) (r : side),
      (RecT (l <~
        (([1] : zF) ^ n)) (TDig D2) (List.replicate (m - 2) D2) D1 ((([0] : zF) ^ (2 * I)) +>
          r)) ==>*
        (l <⟪S.SA⟫ (([0] : zF) ^ (n + c)) +> OVT +> REM +> r))
    (HS1 : ∀ (l0 r : side),
      (RecT l0 (TDig D2) WX D2 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> REM +> r)) ==>*
        (RecT (S2L l0 (TDig D2) WX D2 <~ (([1] : zF) ^ ex)) TLone D dl r))
    (HWXv : 3 * wv (WX ++ [D2]) = 2 * (4 : ℤ) ^ (m - 1) - 2 * (m : ℤ) - 4)
    (HC : ∀ (W : List dg) (d : dg) (k : ℕ) (l0 r : side),
      Inv W d → d ≠ Dm → sv false (W ++ [d]) = true → W.length = m - 2 →
      wv (W ++ [d]) + (k : ℤ) = wv (WX ++ [D2]) →
      ∃ NX, ((RecT l0 (TDig D2) W d ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ NX)) (TDig D2) WX D2 r)) ∧
        NX + cls (WX ++ [D2]) = cls (W ++ [d]) + 2 * k)
    (HDl : D.length = m - 2)
    (HDI : Inv D dl)
    (Hdl : dl ≠ Dm)
    (Hk2 : 3 * (wv (D ++ [dl]) + (k2 : ℤ)) = 2 * (4 : ℤ) ^ (m - 2 + 1) - 5)
    (HP : cls (D ++ [dl]) + ex = 2 * I + 4 * m - 11)
    (HxZ : 3 * ((cls (D ++ [dl]) : ℤ) + (ex : ℤ)) - 6 * wv (D ++ [dl]) =
      2 * (4 : ℤ) ^ (m - 2 + 1) + 12 * ((m - 2 : ℕ) : ℤ) + 1)
    (HG : ∀ (l0 : side) (x : ℕ) (T : side),
      x + 3 * (m - 2) + 3 = 2 * (4 ^ (m - 2 + 1) - 4) → Glued KS l0 WX (m - 2) x W1 T)
    (HW1 : count3 W1 = 0)
    (HW1h : ∃ W1', W1 = D0 :: Dm :: W1')
    (HW1l : W1.length = 2 * m - 7)
    (W : List dg) (d : dg) (N R : ℕ) (HL : LevD m E W d N R) :
    Next (2 * m + 1) (2 * E + 1) W d N R := by
  obtain ⟨HI, Hd, Hsv, Hl, Hv, HE, Hrun⟩ := HL
  obtain ⟨merge_cells, MT_3free, ML_ne, MT_len, MT_inv, SA_C⟩ := S.mf
  have Hdt : dtop (TDig D2) := Or.inl rfl
  have Hdl' : dtop TLone := Or.inr rfl
  have P1 := pow4_lin (m - 3)
  rw [show m - 3 + 2 = m - 1 by omega] at P1
  obtain ⟨k1, Hk1⟩ := count_to_top W d (by rw [Hl, show m - 2 + 1 = m - 1 by omega]; omega)
  rw [Hl, show m - 2 + 1 = m - 1 by omega] at Hk1
  have Hk1q : q + 2 ≤ k1 := by omega
  have Hx : cls (D ++ [dl]) + 2 * k2 + ex = 2 * (4 ^ (m - 2 + 1) - 4) + 4 * (m - 2) + 5 := by
    have PZ := p4nat (m - 2 + 1)
    have P4 : (4 : ℤ) ≤ (4 : ℤ) ^ (m - 2 + 1) := by
      rw [pow4_S]; have := pow4_ge1 (m - 2); omega
    omega
  set kX := k1 - q
  have HkX : 2 * kX + 1 + 4 * m = E + 2 * k1 := by omega
  have HvX : wv (W ++ [d]) + (kX : ℤ) = wv (WX ++ [D2]) := by omega
  have Hk1' : 3 * (wv (W ++ [d]) + (k1 : ℤ)) = 2 * (4 : ℤ) ^ (W.length + 1) - 5 := by
    rw [Hl, show m - 2 + 1 = m - 1 by omega]; exact Hk1
  have Hk2' : 3 * (wv (D ++ [dl]) + (k2 : ℤ)) = 2 * (4 : ℤ) ^ (D.length + 1) - 5 := by
    rw [HDl]; exact Hk2
  obtain ⟨Nc, _, C1⟩ := count_maxQ (TDig D2) [] Hdt rfl k1 W d z0inf HI Hd Hk1'
  obtain ⟨NX, _, CX⟩ := HC W d kX z0inf z0inf HI Hd Hsv Hl HvX
  obtain ⟨Nc2, _, C2⟩ := count_maxQ TLone [] Hdl' rfl k2 D dl z0inf HDI Hdl Hk2'
  rw [Hl, cls_app (List.replicate (m - 2) D2) [D1], cls_rep2] at C1
  rw [HDl, cls_app (List.replicate (m - 2) D2) [D1], cls_rep2] at C2
  dsimp only [cls, cl] at C1 C2
  set x := Nc2 + ex
  have Hxx : x + 3 * (m - 2) + 3 = 2 * (4 ^ (m - 2 + 1) - 4) := by omega
  obtain ⟨Rt, _, CG⟩ := HG z0inf x z0inf Hxx
  have LS := S3B_len KS KS1 KSs (m - 2) x (by omega)
  have LZ := SG_Z2 (m - 2) (by omega)
  obtain ⟨W1', EW1⟩ := HW1h
  set REP := REPof W1
  obtain ⟨Htok, Hne, H3⟩ := REP_ok D0 (Dm :: W1') (by rw [← EW1]; exact HW1) rfl
  rw [← EW1] at Htok Hne H3
  change toks (D2 :: REP) = 3 :: (toks W1 ++ [2]) at Htok
  change REP ≠ [] at Hne
  change count3 REP = 0 at H3
  obtain ⟨ER, LR⟩ := cls_rep REP W1 Htok
  set Mz := 2 * k1 + 2 * I + 2 * k2 + Z2 (m - 2) + 7 + S.MZ
  have Hrec : ∀ r : side,
      (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d ((([0] : zF) ^ Mz) +> r)) ==>+
        (RecT (z0inf <~ (([1] : zF) ^ (R + NX + Rt + S.MR))) (TDig D2) (REP ++ S.MT) S.ML r) := by
    intro r
    have hMz : (([0] : zF) ^ Mz) +> r =
        (([0] : zF) ^ (2 * k1)) +> (([0] : zF) ^ (2 * I)) +> (([0] : zF) ^ (2 * k2)) +>
          (([0] : zF) ^ (Z2 (m - 2))) +> (([0] : zF) ^ 7) +> (([0] : zF) ^ S.MZ) +> r := by
      unfold Mz; simp only [zeros_split]
    rw [hMz]
    set r1 :=
      (([0] : zF) ^ (2 * k2)) +> (([0] : zF) ^ (Z2 (m - 2))) +> (([0] : zF) ^ 7) +>
        (([0] : zF) ^ S.MZ) +> r
    obtain ⟨Nc', S1, C1'⟩ :=
      count_maxQ (TDig D2) [] Hdt rfl k1 W d (z0inf <~ (([1] : zF) ^ R)) HI Hd Hk1'
    rw [Hl, cls_app (List.replicate (m - 2) D2) [D1], cls_rep2] at C1'
    dsimp only [cls, cl] at C1'
    have hNc : Nc' = Nc := by omega
    subst Nc'
    rw [Hl] at S1
    dsimp only [List.nil_append] at S1
    have Ho : (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d ((([0] : zF) ^ (2 * k1)) +>
      (([0] : zF) ^ (2 * I)) +> r1)) ==>+
        (z0inf <⟪S.SA⟫ (([0] : zF) ^ (Nc + R + c)) +> OVT +> REM +> r1) := by
      apply ev_prog _ (by intro E0; exact SA_C (Option.some.inj E0.symm))
      follow (S1 ((([0] : zF) ^ (2 * I)) +> r1))
      rw [ones_sides]
      exact HF z0inf (Nc + R) r1
    refine z02 Ho ?_; clear Ho
    have h_add_c : Nc + R + c = (Nc + R + c - 1) + 1 := by omega
    rw [h_add_c]
    follow
      (replay (fun r => RecT (z0inf <~
        (([1] : zF) ^ R)) (TDig D2) W d r) N Hrun (Nc + R + c - 1) (OVT +> REM +> r1) (by omega))
    try dsimp only
    rw [OVT_split, zeros_shift (Nc + R + c - 1 + 2 - N) (2 * kX) _ (by omega)]
    obtain ⟨NX', SX, CX'⟩ :=
      HC W d kX (z0inf <~ (([1] : zF) ^ R)) ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> REM +>
        r1) HI Hd Hsv Hl HvX
    have hNX : NX' = NX := by omega
    subst NX'
    follow SX
    follow (HS1 (z0inf <~ (([1] : zF) ^ R) <~ (([1] : zF) ^ NX)) r1)
    dsimp only [r1]
    obtain ⟨Nc2', S2, C2'⟩ := count_maxQ TLone [] Hdl' rfl k2 D dl
      (S2L (z0inf <~ (([1] : zF) ^ R) <~ (([1] : zF) ^ NX)) (TDig D2) WX D2 <~
        (([1] : zF) ^ ex)) HDI Hdl Hk2'
    rw [HDl, cls_app (List.replicate (m - 2) D2) [D1], cls_rep2] at C2'
    dsimp only [cls, cl] at C2'
    have hNc2 : Nc2' = Nc2 := by omega
    subst Nc2'
    dsimp only [List.nil_append] at S2
    follow (S2 ((([0] : zF) ^ (Z2 (m - 2))) +> (([0] : zF) ^ 7) +> (([0] : zF) ^ S.MZ) +> r))
    rw [HDl, ones_sides, S2L_eq]
    set l0X := z0inf <~ (([1] : zF) ^ R) <~ (([1] : zF) ^ NX)
    set lS := lstack (D2 :: WX.reverse) (base (TDig D2) l0X) <~ [0, 0] <~ [0, 1, 1, 1]
    follow (s2_run (m - 2) (by omega) lS x ((([0] : zF) ^ 7) +> (([0] : zF) ^ S.MZ) +> r))
    rcases EK : KS (m - 2) x with _ | ⟨k, ks⟩
    · exact False.elim (KS_nn (m - 2) x (by omega) EK)
    · have h7 : (([0] : zF) ^ 7) +> (([0] : zF) ^ S.MZ) +> r =
        [0, 0, 0, 0, 0, 0, 0] +> (([0] : zF) ^ S.MZ) +> r := rfl
      rw [h7]
      follow (s2end k ks lS ((([0] : zF) ^ S.MZ) +> r))
      have hEXR : S.EXR +> (([0] : zF) ^ S.MZ) +> r =
        [1, 1, 1, 1, 1, 1] +> [1, 1, 1, 1, 1, 1] +> S.EXT1 +> (([0] : zF) ^ S.MZ) +> r := rfl
      rw [hEXR]
      obtain ⟨Rt', SG', CG'⟩ := HG l0X x (S.EXT1 +> (([0] : zF) ^ S.MZ) +> r) Hxx
      have hRt : Rt' = Rt := by omega
      subst Rt'
      rw [EK] at SG'
      follow SG'
      follow (merge REP W1 (l0X <~ (([1] : zF) ^ Rt)) r Hne H3 Htok)
      unfold l0X
      rw [ones4]
  have ER0 : REP = D0 :: repair 3 W1' := by unfold REP; rw [EW1]; rfl
  refine ⟨REP ++ S.MT, N + Mz, R + NX + Rt + S.MR, ⟨?_, ML_ne, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold Inv
    obtain ⟨s', Es⟩ := scan_3free false REP H3
    rw [List.append_assoc]
    exact ok_app_r false REP s' (S.MT ++ [lowc S.ML]) Es (MT_inv s')
  · apply sv_3free
    rw [List.append_assoc, count3_app, H3, MT_3free]
  · rw [List.length_append, MT_len, LR, HW1l]; omega
  · have Lr : ((repair 3 W1' ++ S.MT) ++ [S.ML]).length = 2 * m - 1 := by
      have L0 : REP.length = (repair 3 W1').length + 1 := by rw [ER0]; rfl
      rw [List.length_append, List.length_append, MT_len]; dsimp [List.length]; omega
    rw [ER0, List.cons_append, List.cons_append, wv_cons]
    dsimp only [dv]
    have U := wv_le3 ((repair 3 W1' ++ S.MT) ++ [S.ML])
    rw [Lr] at U
    have hpow : (4 : ℤ) ^ (2 * m + 1 - 1) = 4 * (4 : ℤ) ^ (2 * m - 1) := by
      rw [show 2 * m + 1 - 1 = (2 * m - 1) + 1 by omega, pow4_S]
    have hp4 : (0 : ℤ) ≤ (4 : ℤ) ^ (2 * m - 1) := by
      have := pow4_ge1 (2 * m - 1); omega
    rw [hpow]; omega
  · rw [cls_app (REP ++ S.MT) [S.ML], cls_app REP S.MT]
    dsimp only [cls]
    rw [cls_app (W1 ++ [Dm, Dm, D3, Dm, D3, D0]) [D0], cls_app W1 [Dm, Dm, D3, Dm, D3, D0]] at CG
    dsimp only [cls, cl] at CG
    have hmf : 3 * (S.MYs.length + 1) + cls S.MT + cl S.ML = 52 + S.MZ := S.mf.1
    have hMR : S.MR = 3 * (S.MYs.length + 1) := rfl
    omega
  · intro r
    rw [zeros_split]
    exact stepStar_trans (Hrun _) (zPs (Hrec r))
  · intro r
    rw [show N + Mz - N = Mz by omega]
    exact Hrec r

theorem HC_E (a J : ℕ) (W : List dg) (d : dg) (k : ℕ) (l0 r : side)
    (hI : Inv W d) (hd : d ≠ Dm) (hs : sv false (W ++ [d]) = true)
    (hl : W.length = a + (J + 1))
    (hv : wv (W ++ [d]) + (k : ℤ) =
      wv ((List.replicate a D2 ++ [Dm] ++ List.replicate J D2) ++ [D2]))
    (hb : 3 * wv ((List.replicate a D2 ++ [Dm] ++ List.replicate J D2) ++
      [D2]) < 2 * ((4 : ℤ) ^ (W.length + 1) - 1)) :
    Run l0 (TDig D2) W d ((([0] : zF) ^ (2 * k)) +> r) (List.replicate a D2 ++ [Dm] ++
      List.replicate J D2) D2 r (2 * k) := by
  obtain ⟨ws', d0', N, S1, hI', hd', hl', hw, hc, hs'⟩ :=
    incKQ (TDig D2) [] (Or.inl rfl) rfl k W d l0 r hI hd (by omega)
  dsimp only [List.nil_append] at S1
  have EW : (List.replicate a D2 ++ [Dm] ++ List.replicate J D2) ++ [D2] =
      List.replicate a D2 ++ Dm :: List.replicate (J + 1) D2 := by
    rw [← repeat_app1 D2 J]; simp [List.append_assoc]
  have E : ws' ++ [d0'] = (List.replicate a D2 ++ [Dm] ++ List.replicate J D2) ++ [D2] := by
    rw [EW]
    apply unique_m2 a J (ws' ++ [d0']) (hs' hs)
    · simp [hl', hl]; omega
    · rw [hw, ← EW]
      exact hv
  have hinj := List.append_inj E (by simp [hl', hl])
  rcases hinj with ⟨rfl, hd0⟩
  simp only [List.cons.injEq, and_true] at hd0
  subst hd0
  exact ⟨N, S1, hc⟩

theorem HC_O (WX W : List dg) (d : dg) (k : ℕ) (l0 r : side)
    (hI : Inv W d) (hd : d ≠ Dm) (hp : ∀ x ∈ WX ++ [D2], pos012 x)
    (hl : WX.length = W.length)
    (hv : wv (W ++ [d]) + (k : ℤ) = wv (WX ++ [D2]))
    (hb : 3 * wv (WX ++ [D2]) < 2 * ((4 : ℤ) ^ (W.length + 1) - 1)) :
    Run l0 (TDig D2) W d ((([0] : zF) ^ (2 * k)) +> r) WX D2 r (2 * k) := by
  obtain ⟨w1, e1, N, hs, hI', hd', hl1, hw, hcl, _⟩ :=
    incKQ (TDig D2) [] (Or.inl rfl) rfl k W d l0 r hI hd (by omega)
  dsimp only [List.nil_append] at hs
  have E : w1 ++ [e1] = WX ++ [D2] := by
    apply inv_unique (w1 ++ [e1]) (WX ++ [D2]) false
    · simp [hl1, hl]
    · exact Inv_word w1 e1 hI'
    · exact hp
    · rw [hw, hv]
  have hinj := List.append_inj E (by simp [hl1, hl])
  rcases hinj with ⟨rfl, he1⟩
  simp only [List.cons.injEq, and_true] at he1
  subst he1
  exact ⟨N, hs, hcl⟩

end Counter

def forceBCfg {α : Sort _} (x : BoundedConfig.BCfg (Fin 2) (Fin 6))
    (k : BoundedConfig.BCfg (Fin 2) (Fin 6) → α) : α :=
  BoundedConfig.BCfg.casesOn (motive := fun _ => α) x (fun l r s sgn => k ⟨l, r, s, sgn⟩)

def runSteps (tm : Machine (Fin 2) (Fin 6)) :
    Nat → BoundedConfig.BCfg (Fin 2) (Fin 6) → Option (BoundedConfig.BCfg (Fin 2) (Fin 6))
  | 0, x => some x
  | n + 1, x =>
    match BoundedConfig.step tm x with
    | none => none
    | some x' => forceBCfg x' (runSteps tm n)

theorem runSteps_spec (tm : Machine (Fin 2) (Fin 6)) (n : Nat)
    (x x' : BoundedConfig.BCfg (Fin 2) (Fin 6))
    (h : runSteps tm n x = some x') (l₀ r₀ : ListBlank (Fin 2)) :
    (BoundedConfig.toCfg x l₀ r₀) [tm]⊢* (BoundedConfig.toCfg x' l₀ r₀) := by
  induction n generalizing x with
  | zero => cases h; exact stepStar_refl tm _
  | succ n ih =>
    dsimp [runSteps] at h
    rcases hst : BoundedConfig.step tm x with _ | y <;> rw [hst] at h
    · cases h
    · cases y; dsimp [forceBCfg] at h
      exact stepStar_trans ⟨1, BoundedConfig.step_spec tm x hst l₀ r₀⟩ (ih _ h)

def Rls : List dg → zF
  | [] => []
  | d :: ds => Rl d ++ Rls ds

theorem lstack_Rls (ds : List dg) (l : side) : lstack ds l = Rls ds +> l := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [lstack, Rls, ih, listblank_append_right_assoc]

theorem ones_replicate (R : ℕ) : (([1] : zF) ^ R) = List.replicate R 1 := by
  induction R with
  | zero => rfl
  | succ R ih => rw [pow_succ_list, ih]; rfl

theorem zeros_replicate (R : ℕ) : (([0] : zF) ^ R) = List.replicate R 0 := by
  induction R with
  | zero => rfl
  | succ R ih => rw [pow_succ_list, ih]; rfl

theorem replicate_zero_default (P : ℕ) : List.replicate P (0 : Fin 2) +> (default : side) =
    default := by
  induction P with
  | zero => rfl
  | succ P ih => rw [List.replicate_succ, listblank_append_cons, ih, z00]

section CounterParts
variable [S : TranslatedCounterSpec]
local infix:50 " ==>* " => Steps
local infix:50 " ==>+ " => fun c₁ c₂ => c₁ [S.tm]⊢⁺ c₂
local macro "follow " e:term : tactic => `(tactic| refine Steps_trans ($e) ?_)
def cE (j : ℕ) : List dg := [D0, D1, D1] ++ List.replicate j D2 ++ [D1]
omit S in
theorem cE_len (j : ℕ) : (cE j).length = j + 4 := by
  simp [cE]

omit S in
theorem cE_cls (j : ℕ) : cls (cE j) = 7 * j + 30 := by
  simp only [cE, cls_app, cls_rep2, cls, cl]; omega

omit S in
theorem cE_lv (j : ℕ) : lv (cE j ++ [D3]) = 1296 * (4 : ℤ) ^ j - 11 := by
  unfold cE
  have h_assoc : ([D0, D1, D1] ++ List.replicate j D2 ++ [D1]) ++ [D3] =
      [D0, D1, D1] ++ List.replicate j D2 ++ [D1, D3] := by simp [List.append_assoc]
  rw [h_assoc, lv_x3]
  have h79 : lv [D0, D1, D1] = 79 := by rfl
  rw [h79]; ring

omit S in
theorem cE_pos (j : ℕ) : ∀ x ∈ cE j, pos012 x := by
  intro x hx
  unfold cE at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl) | hx) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact pos012_repeat2 j x hx
  · exact Or.inr (Or.inl rfl)

omit S in
theorem count3_cE (j : ℕ) : count3 (cE j) = 0 := by
  unfold cE
  simp [count3_app, count3_repeat2, count3]

omit S in
theorem rev_cE (j : ℕ) : (cE j).reverse = D1 :: (List.replicate j D2 ++ [D1, D1, D0]) := by
  unfold cE
  simp [List.reverse_append, List.append_assoc]

omit S in
theorem lone_E (A j : ℕ) :
    List.replicate A Dm ++ [D0, D1] ++ List.replicate (j + 1) Dm =
      (List.replicate A Dm ++ [D0, D1] ++ List.replicate j Dm) ++ [Dm] := by
  rw [← repeat_app1 Dm j]
  simp [List.append_assoc]

omit S in
theorem wv_m_in (A C : ℕ) :
    wv (List.replicate A D2 ++ [Dm] ++ List.replicate C D2) =
      wv (List.replicate (A + 1 + C) D2) - 3 * (4 : ℤ) ^ C := by
  induction A with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.singleton_append, Nat.zero_add,
      Nat.one_add]
    rw [wv_cons Dm, List.replicate_succ, wv_cons D2, List.length_replicate, dv, dv]
    ring
  | succ A ih =>
    have h1 : List.replicate (A + 1) D2 ++ [Dm] ++ List.replicate C D2 =
        D2 :: (List.replicate A D2 ++ [Dm] ++ List.replicate C D2) := by
      simp [List.replicate_succ]
    have h2 : List.replicate (A + 1 + 1 + C) D2 = D2 :: List.replicate (A + 1 + C) D2 := by
      rw [show A + 1 + 1 + C = (A + 1 + C) + 1 by omega, List.replicate_succ]
    rw [h1, h2, wv_cons D2, wv_cons D2, ih]
    simp only [List.length_append, List.length_replicate, List.length_singleton, dv]
    have hlen : A + 1 + C = A + (1 + C) := by omega
    rw [show A + 1 + C = A + 1 + C from rfl]
    ring

omit S in
theorem scan_dm0 (s : Bool) (a : ℕ) (X : List dg) :
    scan s (List.replicate a Dm ++ D0 :: X) = scan true X := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih => simpa [List.replicate_succ, scan] using ih true

omit S in
theorem scan_2s (s : Bool) (n : ℕ) (X : List dg) :
    scan s (List.replicate n D2 ++ X) = scan s X := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, scan] using ih

omit S in
theorem rep_app2 {α : Type*} (x : α) (e : ℕ) :
    List.replicate e x ++ [x, x] = x :: x :: List.replicate e x := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ, ih]

theorem fire_even (j : ℕ) (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (U (288 * 4 ^ j - 5) 0 ++
      [Dm]) D2 ((([0] : zF) ^ (2 * (432 * 4 ^ j - 5))) +> [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 3 * (288 * 4 ^ j - 6) + 5)) +> OVT +>
        Ercat (List.replicate (j + 1) D2 ++ [D1, D1, D0] ++
          List.replicate (288 * 4 ^ j - 7 - j) Dm) +> Zl D1 +> r) := by
  have hP := pow4_pos j
  have hZ := p4nat j
  have hdt : dtop (TDig D2) := Or.inl rfl
  obtain ⟨L', d0', K, hR, hI', hd', _⟩ :=
    vrun_exists hdt (432 * 4 ^ j - 7) [Dm] D2 inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by
      decide⟩
  have hPge := p4nat_ge j
  obtain ⟨hEL, rfl, hlen, hcl⟩ := vrun_top hR hI' hd' (cE_pos j)
    (by rw [cE_lv, ← hZ]; push_cast; omega)
    (by rw [cE_len, pow_add, ← hZ]; have : (4 : ℤ) ^ 4 = 256 := rfl; omega)
  rw [cE_len, cE_cls] at hcl
  rw [cE_len] at hEL hlen
  have hEK : K = 288 * 4 ^ j - 6 := by omega
  subst hEK
  have hmul : 2 * (432 * 4 ^ j - 5) = 2 * (432 * 4 ^ j - 7) + 4 := by omega
  rw [hmul, zeros_split]
  change (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (U (288 * 4 ^ j - 5) 0 ++ [Dm]) D2
    ((([0] : zF) ^ (2 * (432 * 4 ^ j - 7))) +> ([0, 0] +> [0, 0] +> [0, 0] +> r))) ==>* _
  follow (vlift hR hdt (288 * 4 ^ j - 5) (l <~ (([1] : zF) ^ n)) ([0, 0] +> [0, 0] +> [0, 0] +>
    r) (by omega))
  have hsub : 288 * 4 ^ j - 5 - (288 * 4 ^ j - 6) = 1 := by omega
  rw [hsub, hEL]
  set e := (288 * 4 ^ j - 6) + 1 - (j + 4)
  set X := List.replicate e Dm ++ cE j
  have hX : count3 X = 0 := by simp [X, count3_app, count3_repeatm, count3_cE]
  have hEX : X.reverse = D1 :: (List.replicate j D2 ++ [D1, D1, D0] ++ List.replicate e Dm) := by
    simp [X, List.reverse_append, List.reverse_replicate, rev_cE, List.append_assoc]
  set rout := (List.replicate j D2 ++ [D1, D1, D0] ++ List.replicate e Dm) ++ [Dm, D3]
  have R1 : RP (TDig D2) [] (D2 :: D3 :: X) [] (TDig D2) (D1 :: rout) := by
    apply RP.RP_can _ _ _ _ _ _ _ (by decide)
    apply RP.RP_fire _ [] D2 _ _ _ _ (Or.inr rfl)
    dsimp only [sc]
    have hrout : D1 :: rout = X.reverse ++ [Dm, D3] := by
      rw [hEX]; simp [rout, List.append_assoc]
    rw [hrout]
    exact rp_copy (TDig D2) X hX [Dm, D3]
  set Y := Dm :: List.replicate e Dm ++ [D0, D1, D1] ++ List.replicate (j + 1) D2
  have hY : count3 Y = 0 := by simp [Y, count3, count3_app, count3_repeatm, count3_repeat2]
  have hEY : (D2 :: rout).reverse = D3 :: Y := by
    simp only [rout, Y, List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc]
    rw [← repeat_app1 D2 j]
  have R2 : RP (TDig D2) [] (D2 :: rout).reverse [] (TDig D3) (Y.reverse ++ [Dm]) := by
    rw [hEY]
    exact RP.RP_top Y [] (TDig D3) (Y.reverse ++ [Dm]) (rp_copy (TDig D3) Y hY [Dm])
  change (RecT (l <~ (([1] : zF) ^ n) <~
    (([1] : zF) ^ (3 * (288 * 4 ^ j - 6)))) (TDig D2) (D2 :: D3 :: X) D3
    ([0, 0] +> ([0, 0] +> [0, 0] +> r))) ==>* _
  follow (recT_trans (l <~ (([1] : zF) ^ n) <~
    (([1] : zF) ^ (3 * (288 * 4 ^ j - 6)))) (TDig D2) D2 (D3 :: X) [] (TDig D2)
    D1 D2 rout [] (TDig D3) (Y.reverse ++ [Dm]) ([0, 0] +> [0, 0] +> r)
    (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩) R1 (Or.inr (Or.inl rfl)) R2
      (Or.inr (Or.inr (Or.inl rfl))))
  follow (recT_fast (l <~ (([1] : zF) ^ n) <~ (([1] : zF) ^ (3 * (288 * 4 ^ j - 6))) <~ [1, 1, 1] <~
    [] <~ [1, 1, 1] <~ [])
    (TDig D3) (Y.reverse ++ [Dm]).reverse D0 ([0, 0] +> r) (Or.inl rfl))
  have hones : l <~ (([1] : zF) ^ n) <~ (([1] : zF) ^ (3 * (288 * 4 ^ j - 6))) <~ [1, 1, 1] <~
    [] <~ [1, 1, 1] <~ [] =
      l <~ (([1] : zF) ^ (n + 3 * (288 * 4 ^ j - 6) + 5)) <~ [1] := by
    change l <~ (([1] : zF) ^ n) <~ (([1] : zF) ^ (3 * (288 * 4 ^ j - 6))) <~ (([1] : zF) ^ 3) <~
      (([1] : zF) ^ 3) =
      l <~ (([1] : zF) ^ (n + 3 * (288 * 4 ^ j - 6) + 5)) <~ (([1] : zF) ^ 1)
    rw [ones_join, ones_join, ones_join, ones_join]
    congr 2
  rw [hones]
  dsimp only [sc]
  follow (recT_ovf l (n + 3 * (288 * 4 ^ j - 6) + 5) (Y.reverse ++ [Dm]).reverse D1 r (Or.inl rfl))
  have hrevY : ((Y.reverse ++ [Dm]).reverse).reverse =
      List.replicate (j + 1) D2 ++ [D1, D1, D0] ++ List.replicate (288 * 4 ^ j - 7 - j) Dm := by
    have hDm2 : List.replicate (288 * 4 ^ j - 7 - j) Dm = List.replicate e Dm ++ [Dm, Dm] := by
      rw [show 288 * 4 ^ j - 7 - j = e + 2 by omega, List.replicate_add]
      rfl
    rw [List.reverse_reverse, hDm2]
    simp only [Y, List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.nil_append, List.cons_append, List.append_assoc]
  rw [hrevY]

omit S in
theorem lv_LrE (p : ℕ) : lv (LrE p) = 18 * (4 : ℤ) ^ p + 1 := by
  unfold LrE
  rw [lv_app, List.length_replicate, lv_dms]
  have h19 : lv [D0, D1] = 19 := rfl
  rw [h19]; ring

omit S in
theorem inv_mid (Y : List dg) (c : ℕ) (h : scan false Y = some true) :
    Inv (Y ++ [D1, D1] ++ List.replicate c D2 ++ [D3]) D0 := by
  unfold Inv ok
  dsimp only [lowc]
  have hassoc : (Y ++ [D1, D1] ++ List.replicate c D2 ++ [D3]) ++ [D0] =
      Y ++ ([D1, D1] ++ List.replicate c D2 ++ [D3, D0]) := by simp [List.append_assoc]
  rw [hassoc, scan_app, h]
  clear hassoc h
  dsimp only [scan, List.cons_append]
  induction c with
  | zero => decide
  | succ c ih => exact ih

theorem eo_a (t R : ℕ) (l0 tail : side) (hR : 2 * t + 11 ≤ R) :
    Run l0 TLone (zm R ++ LrE (2 * t + 1) ++ [D1, D1] ++ List.replicate (R - 2) D2) D3
      ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +> tail))
      (zm R ++ [D1, D1] ++ List.replicate (2 * t + 1) Dm ++ [D1, D1] ++
        List.replicate (R - 1) D2) D3 tail
      (6 + 2 * (4 ^ (R + 2 * t + 4) - 1)) := by
  set p := 2 * t + 1
  set B := [D1] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3]
  have HB : Inv B D0 := by
    unfold B
    have hassoc : [D1] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3] =
        ([D1] ++ List.replicate p Dm) ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3] := by
          simp [List.append_assoc]
    rw [hassoc]
    apply inv_mid
    dsimp only [List.cons_append, List.nil_append, scan]
    exact scan_dms1 p
  have LB : B.length = R + p + 2 := by unfold B; simp; omega
  have HA := pow4_ge1 p
  have HU := pow4_ge R
  have AU : (4 : ℤ) ^ R ≤ (4 : ℤ) ^ (p + R) := pow4_mono R (p + R) (by omega)
  have EY : lv ([D1] ++ List.replicate p Dm ++ [D1, D1]) = 96 * (4 : ℤ) ^ p + 31 := by
    rw [lv_app ([D1] ++
      List.replicate p Dm) [D1, D1], lv_app [D1] (List.replicate p Dm), List.length_replicate,
        lv_dms]
    have h7 : lv [D1] = 7 := rfl
    have h4 : (4 : ℤ) ^ ([D1, D1] : List dg).length = 16 := rfl
    rw [h7, lv11, h4]; ring
  have ET : lv (([D1] ++ List.replicate p Dm ++ [D1, D1]) ++ List.replicate (R - 1) D2 ++ [D3]) =
      96 * (4 : ℤ) ^ (p + R) + 33 * (4 : ℤ) ^ R + 1 := by
    rw [lv_X2s3, EY, show R - 1 + 1 = R by omega]
    calc (96 * (4 : ℤ) ^ p + 31 + 2) * (4 : ℤ) ^ R + 1
      _ = 96 * ((4 : ℤ) ^ p * (4 : ℤ) ^ R) + 33 * (4 : ℤ) ^ R + 1 := by ring
      _ = 96 * (4 : ℤ) ^ (p + R) + 33 * (4 : ℤ) ^ R + 1 := by rw [← pow4_add p R]
  have EB : lv (B ++ [D0]) = 96 * (4 : ℤ) ^ (p + R) + 33 * (4 : ℤ) ^ R + 4 := by
    unfold B
    have hassoc : [D1] ++ List.replicate p Dm ++ [D1, D1] ++ List.replicate (R - 2) D2 ++ [D3] =
        ([D1] ++ List.replicate p Dm ++ [D1, D1]) ++ List.replicate (R - 2) D2 ++ [D3] := by
          simp [List.append_assoc]
    rw [hassoc, shift_rel, show R - 2 + 1 = R - 1 by omega, ET]; ring
  have EC : lv (([D1, D1] ++ List.replicate (R - 1) D2) ++ [D3]) = 33 * (4 : ℤ) ^ R + 1 := by
    rw [lv_X2s3 [D1, D1] (R - 1), show R - 1 + 1 = R by omega, lv11]; ring
  have E2 : (4 : ℤ) ^ (B.length + 1) = 64 * (4 : ℤ) ^ (p + R) := by
    rw [LB, show R + p + 2 + 1 = 3 + (p + R) by omega, pow4_add 3 (p + R)]
    have : (4 : ℤ) ^ 3 = 64 := rfl
    rw [this]
  have EW : ([] : List dg) ++ [D1] ++ List.replicate p Dm ++
    ([D1, D1] ++ List.replicate (R - 1) D2) ++ [D3] =
      ([D1] ++ List.replicate p Dm ++ [D1, D1]) ++ List.replicate (R - 1) D2 ++ [D3] := by
    simp [List.append_assoc]
  have FC : ∀ w ∈ [D1, D1] ++ List.replicate (R - 1) D2, pos012 w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rw [List.mem_singleton] at hw; subst hw; exact Or.inr (Or.inl rfl)
    · exact pos012_repeat2 (R - 1) w hw
  obtain ⟨Rm, Sm, Cm⟩ :=
    xpat_auto (zm R) D0 B D0 0 [] D1 p ([D1, D1] ++
      List.replicate (R - 1) D2) D3 l0 tail (count3_zm R) (Or.inr (Or.inl rfl)) HB (by decide)
        (by omega) (by intro _ h; contradiction) (Or.inl rfl) FC
      (by decide)
    (by omega) (by simp; omega) (by simp [LB]; omega)
    (by rw [EW, ET, EB]; ring) (by omega) (by rw [EW, ET, EC, LB]; omega) (by rw [EC]; simp; omega)
  refine ⟨Rm, ?_, ?_⟩
  · follow (recT_absorb l0 TLone (zm R ++ LrE p ++ [D1, D1] ++ List.replicate (R - 2) D2) D3
      ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +> tail))
    have hassoc : (zm R ++ LrE p ++ [D1, D1] ++ List.replicate (R - 2) D2) ++ [D3] =
      zm R ++ [D0] ++ B := by
      unfold B LrE; simp [List.append_assoc]
    have hlenB : R + 2 * t + 4 = B.length + 1 := by rw [LB]; omega
    rw [hassoc, hlenB]
    follow Sm
    dsimp only [sc, List.replicate]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have hlenB : B.length + 1 = R + 2 * t + 4 := by rw [LB]; omega
    rw [hlenB] at Cm
    unfold B at Cm
    unfold LrE
    cz_all; omega

omit S in
theorem scan_LrE (p : ℕ) : scan true (LrE p) = some true := by
  unfold LrE; dsimp only [List.cons_append, List.nil_append, scan]; exact scan_dms1 p

theorem s3_Eodd (t R : ℕ) (l0 rest : side)
    (hR : 2 * t + 11 ≤ R) (hN : ((2 * R + 2 * t + 3 : ℕ) : ℤ) ≤ 72 * (4 : ℤ) ^ (2 * t + 1)) :
    S3run l0 (List.replicate (2 * R) Dm ++ LrE (2 * t + 1) ++ [D2]) (2 * R + 2 * t + 3)
      ((zm R ++ [D1, D1] ++ zm t ++ [D0] ++ [D2, Dm, Dm]) ++ zm (R + t - 2) ++ [D0]) rest := by
  set p := 2 * t + 1
  set N := 2 * R + 2 * t + 3
  have LZ : (LrE p ++ [D2]).length = p + 3 := by unfold LrE; simp
  have HlX : (LrE p ++ [D1]).length = (LrE p ++ [D2]).length := by simp
  have EL := lv_LrE p
  have HA := pow4_ge1 p
  have EX2 : lv ((LrE p ++ [D1]) ++ [D2]) = 288 * (4 : ℤ) ^ p + 34 := by
    rw [lv_snoc, lv_snoc, EL]; dsimp only [dv]; ring
  have EG2 : lv (gw ((LrE p ++ [D1]) ++ [D1]) 2) = 1152 * (4 : ℤ) ^ p + 133 := by
    rw [lv_gw _ 2 (by omega), EL]; dsimp; ring
  have PN : 4096 * (4 : ℤ) ^ p ≤ (4 : ℤ) ^ (N - 1) := by
    have hmono := pow4_mono (p + 6) (N - 1) (by omega)
    rw [pow4_add p 6] at hmono
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R) Dm ++ LrE p ++ [D2] =
      List.replicate (2 * R) Dm ++ (LrE p ++ [D2]) := by simp [List.append_assoc]
  rw [hassoc_in]
  apply s3_skel (2 * R) (LrE p ++ [D2]) (LrE p ++ [D1]) N (R - 1) (R + t)
    (zm R ++ [D1, D1] ++ zm t ++ [D0] ++ [D2, Dm, Dm]) l0 rest
    (by omega) HlX (by omega) (by omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R - 1) (LrE p) (by omega) (scan_LrE p))
    (lv_restart_rel (LrE p))
    (by
      rw [List.append_assoc, scan_app]
      have hsc : scan false (LrE p) = some true := by
        unfold LrE; dsimp only [List.cons_append, List.nil_append, scan]; exact scan_dms1 p
      rw [hsc]; rfl)
    (by omega) (by rw [HlX, LZ]; omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : N - (R - 1) + 1 = R + 2 * t + 5 := by omega
  have h2 : R + 2 * t + 5 - (R + t) = t + 5 := by omega
  rw [h1, h2]
  have CL : (SG (R + 2 * t + 5) (t + 5)).length =
      6 + 2 * (4 ^ (R + 2 * t + 5) - 1) +
        (6 + 2 * (4 ^ (R + 2 * t + 4) - 1) +
          ((SG (2 * t + (R - 1) + 4) (t + 1)).length + (SG (R + t + 2) 2).length)) := by
    rw [show t + 5 = ((t + 1 + 2) + 1) + 1 by omega, SG_len, SG_len, SG_split_len _ (t + 1) 2]
    rw [show R + 2 * t + 5 - 1 - 1 = 2 * t + (R - 1) + 4 by omega]
    rw [show R + 2 * t + 5 - 1 = R + 2 * t + 4 by omega]
    rw [show 2 * t + (R - 1) + 4 - (t + 1) = R + t + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [D0] D1 (2 * t + 1) (R - 1) 1 (R + 2 * t + 5) B d l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +>
      SG (R + 2 * t + 3) (t + 1) +> SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)
    (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have EW : zm (R - 1) ++ [D0] ++ List.replicate 1 Dm ++ [D0] ++ [D1] ++
    List.replicate (2 * t + 1) Dm ++ [D1, D1] ++ List.replicate (R - 1 - 1) D2 =
      zm R ++ LrE (2 * t + 1) ++ [D1, D1] ++ List.replicate (R - 2) D2 := by
    rw [zm_pred R (by omega), show R - 1 - 1 = R - 2 by omega]
    unfold LrE; simp [List.replicate, List.append_assoc]
  rw [EW] at S1 C1
  obtain ⟨R2, S2, C2⟩ := eo_a t R (l0' <~ (([1] : zF) ^ R1))
    (SG (R + 2 * t + 3) (t + 1) +> SG (R + 2 * t + 3 - (t + 1)) 2 +> tail) hR
  have HQ0 : count3 (zm R ++ [D1, D1]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R3, S3, C3⟩ := tinner (zm R ++ [D1, D1]) HQ0 t 0 (R - 1)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) (SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)
    (by have := pow4_ge (R - 1 + 1); omega)
  have HQ1 : count3 ((zm R ++ [D1, D1]) ++ zm (0 + t) ++ [D0]) = 0 := by
    simp [count3_app, count3_zm, count3]
  obtain ⟨R4, S4, C4⟩ := ttail ((zm R ++ [D1, D1]) ++ zm (0 + t) ++ [D0]) D1 (R + t)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2) <~ (([1] : zF) ^ R3)) tail HQ1
    (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R3 + R2 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 2 * t + 5) (t + 5) +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 5) - 1))) +>
          ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +>
            SG (R + 2 * t + 3) (t + 1) +> SG (R + 2 * t + 3 - (t + 1)) 2 +> tail)) := by
      rw [show t + 5 = ((t + 1 + 2) + 1) + 1 by omega, SG_S, SG_S]
      rw [show R + 2 * t + 5 - 1 - 1 = R + 2 * t + 3 by omega]
      rw [show R + 2 * t + 5 - 1 = R + 2 * t + 4 by omega]
      rw [SG_split _ (t + 1) 2]
    rw [hSG_init]
    follow S1
    follow S2
    have hw3 : zm R ++ [D1, D1] ++ List.replicate (2 * t + 1) Dm ++ [D1, D1] ++
      List.replicate (R - 1) D2 =
        (zm R ++ [D1, D1]) ++ zm 0 ++ List.replicate (2 * t + 1) Dm ++ [D1, D1] ++
          List.replicate (R - 1) D2 := by
      simp [zm, List.append_assoc]
    have hSG3 : SG (R + 2 * t + 3) (t + 1) = SG (2 * t + (R - 1) + 4) (t + 1) := by congr 1; omega
    rw [hw3, hSG3]
    follow S3
    have hw4 : (zm R ++ [D1, D1]) ++ zm (0 + t) ++ [D0] ++ [D1, D1] ++
      List.replicate (R - 1 + (t + 1)) D2 =
        ((zm R ++ [D1, D1]) ++ zm (0 + t) ++ [D0]) ++ [D1] ++ [D1] ++ List.replicate (R + t) D2 :=
          by
      rw [show R - 1 + (t + 1) = R + t by omega]; simp [List.append_assoc]
    have hSG4 : SG (R + 2 * t + 3 - (t + 1)) 2 = SG (R + t + 2) 2 := by congr 1; omega
    rw [hw4, hSG4]
    follow S4
    dsimp only [sc]; rw [Nat.zero_add]
    rw [ones_sides, ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]; rw [show R - 1 + (t + 1) = R + t by omega] at C3
    unfold LrE at C1 C2
    cz_all; omega

theorem s3_Eeven (t R : ℕ) (l0 rest : side)
    (ht : 1 ≤ t) (hR : 2 * t + 11 ≤ R)
      (hN : ((2 * R + 2 * t + 3 : ℕ) : ℤ) ≤ 72 * (4 : ℤ) ^ (2 * t)) :
    S3run l0 (List.replicate (2 * R + 1) Dm ++ LrE (2 * t) ++ [D2]) (2 * R + 2 * t + 3)
      ((zm R ++ [D0, D0, D2, Dm] ++ zm (t - 1) ++ [D0] ++ [D2, Dm, Dm]) ++ zm (R + t - 2) ++
        [D0]) rest := by
  set p := 2 * t
  set N := 2 * R + p + 3
  have LZ : (LrE p ++ [D2]).length = p + 3 := by unfold LrE; simp
  have HlX : (LrE p ++ [D1]).length = (LrE p ++ [D2]).length := by simp
  have EL := lv_LrE p
  have HA := pow4_ge1 p
  have EX2 : lv ((LrE p ++ [D1]) ++ [D2]) = 288 * (4 : ℤ) ^ p + 34 := by
    rw [lv_snoc, lv_snoc, EL]; dsimp only [dv]; ring
  have EG2 : lv (gw ((LrE p ++ [D1]) ++ [D1]) 2) = 1152 * (4 : ℤ) ^ p + 133 := by
    rw [lv_gw _ 2 (by omega), EL]; dsimp; ring
  have PN : 4096 * (4 : ℤ) ^ p ≤ (4 : ℤ) ^ (N - 1) := by
    have hmono := pow4_mono (p + 6) (N - 1) (by omega)
    rw [pow4_add p 6] at hmono
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R + 1) Dm ++ LrE p ++ [D2] =
      List.replicate (2 * R + 1) Dm ++ (LrE p ++ [D2]) := by simp [List.append_assoc]
  rw [hassoc_in]
  apply s3_skel (2 * R + 1) (LrE p ++ [D2]) (LrE p ++ [D1]) N R (R + t)
    (zm R ++ [D0, D0, D2, Dm] ++ zm (t - 1) ++ [D0] ++ [D2, Dm, Dm]) l0 rest
    (by omega) HlX (by omega) (by omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R) (LrE p) (by omega) (scan_LrE p))
    (lv_restart_rel (LrE p))
    (by
      rw [List.append_assoc, scan_app]
      have hsc : scan false (LrE p) = some true := by
        unfold LrE; dsimp only [List.cons_append, List.nil_append, scan]; exact scan_dms1 p
      rw [hsc]; rfl)
    (by omega) (by rw [HlX, LZ]; omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : N - R + 1 = R + 2 * t + 4 := by omega
  have h2 : R + 2 * t + 4 - (R + t) = t + 4 := by omega
  rw [h1, h2]
  have CL : (SG (R + 2 * t + 4) (t + 4)).length =
      6 + 2 * (4 ^ (R + 2 * t + 4) - 1) +
        (6 + 2 * (4 ^ (R + 2 * t + 3) - 1) +
          ((SG (2 * (t - 1) + R + 4) (t - 1 + 1)).length + (SG (R + t + 2) 2).length)) := by
    rw [show t + 4 = (((t - 1 + 1) + 2) + 1) + 1 by
      omega, SG_len, SG_len, SG_split_len _ (t - 1 + 1) 2]
    rw [show R + 2 * t + 4 - 1 - 1 = 2 * (t - 1) + R + 4 by omega]
    rw [show R + 2 * t + 4 - 1 = R + 2 * t + 3 by omega]
    rw [show 2 * (t - 1) + R + 4 - (t - 1 + 1) = R + t + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [D0] D1 (2 * t) R 0 (R + 2 * t + 4) B d l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 3) - 1))) +>
      SG (R + 2 * t + 2) t +> SG (R + 2 * t + 2 - t) 2 +> tail)
    (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have EW : zm R ++ [D0] ++ List.replicate 0 Dm ++ [D0] ++ [D1] ++ List.replicate (2 * t) Dm ++
    [D1, D1] ++ List.replicate (R - 1) D2 =
      zm R ++ [D0] ++ LrE (2 * t) ++ [D1, D1] ++ List.replicate (R - 1) D2 := by
    unfold LrE; simp [List.replicate, List.append_assoc]
  rw [EW] at S1 C1
  obtain ⟨R2, S2, C2⟩ := ee_b (2 * t) R (l0' <~ (([1] : zF) ^ R1))
    (SG (R + 2 * t + 2) t +> SG (R + 2 * t + 2 - t) 2 +> tail) (by omega)
  have HQ0 : count3 (zm R ++ [D0, D0, D2, Dm]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R3, S3, C3⟩ := tinner (zm R ++ [D0, D0, D2, Dm]) HQ0 (t - 1) 0 R
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) (SG (R + 2 * t + 2 - t) 2 +> tail)
    (by have := pow4_ge (R + 1); omega)
  have HQ1 : count3 ((zm R ++ [D0, D0, D2, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) = 0 := by
    simp [count3_app, count3_zm, count3]
  obtain ⟨R4, S4, C4⟩ := ttail ((zm R ++ [D0, D0, D2, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) D1 (R + t)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2) <~ (([1] : zF) ^ R3)) tail HQ1
    (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R3 + R2 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 2 * t + 4) (t + 4) +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 4) - 1))) +>
          ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 3) - 1))) +>
            (SG (R + 2 * t + 2) t +> SG (R + 2 * t + 2 - t) 2 +> tail)))) := by
      rw [show t + 4 = ((t + 2) + 1) + 1 by omega, SG_S, SG_S]
      rw [show R + 2 * t + 4 - 1 - 1 = R + 2 * t + 2 by omega]
      rw [show R + 2 * t + 4 - 1 = R + 2 * t + 3 by omega]
      rw [SG_split _ t 2]
    rw [hSG_init]
    follow S1
    follow S2
    have hw3 : zm R ++ [D0, D0, D2] ++ List.replicate (2 * t) Dm ++ [D1, D1] ++
      List.replicate R D2 =
        (zm R ++ [D0, D0, D2, Dm]) ++ zm 0 ++ List.replicate (2 * (t - 1) + 1) Dm ++ [D1, D1] ++
          List.replicate R D2 := by
      rw [show 2 * t = (2 * (t - 1) + 1) + 1 by omega, List.replicate_succ]
      simp [zm, List.append_assoc]
    have hSG3 : SG (R + 2 * t + 2) t = SG (2 * (t - 1) + R + 4) (t - 1 + 1) := by congr 1 <;> omega
    rw [hw3, hSG3]
    follow S3
    have hw4 : (zm R ++ [D0, D0, D2, Dm]) ++ zm (0 + (t - 1)) ++ [D0] ++ [D1, D1] ++
      List.replicate (R + (t - 1 + 1)) D2 =
        ((zm R ++ [D0, D0, D2, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) ++ [D1] ++ [D1] ++
          List.replicate (R + t) D2 := by
      rw [show R + (t - 1 + 1) = R + t by omega]; simp [List.append_assoc]
    have hSG4 : SG (R + 2 * t + 2 - t) 2 = SG (R + t + 2) 2 := by congr 1; omega
    rw [hw4, hSG4]
    follow S4
    dsimp only [sc]; rw [Nat.zero_add]
    rw [ones_sides, ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]; rw [show R + (t - 1 + 1) = R + t by omega] at C3
    unfold LrE at C1 C2
    cz_all; omega

def REMe (j : ℕ) : zF :=
    Ercat (List.replicate (j + 1) D2 ++ [D1, D1, D0] ++ List.replicate (288 * 4 ^ j - 7 - j) Dm) ++
      Zl D1
def De (j : ℕ) : List dg :=
    List.replicate (288 * 4 ^ j - 7 - j) Dm ++ [D0, D1, D1] ++ List.replicate (j + 1) D2
def WXe (j : ℕ) : List dg :=
    List.replicate (288 * 4 ^ j - j - 6) D2 ++ [Dm] ++ List.replicate (j + 2) D2

theorem stepE (j : ℕ) (W1 : List dg)
    (HG : ∀ (l0 : side) (x : ℕ) (T : side),
      x + 3 * (288 * 4 ^ j - 1 - 2) + 3 = 2 * (4 ^ (288 * 4 ^ j - 1 - 2 + 1) - 4) →
      Glued KS l0 (WXe j) (288 * 4 ^ j - 1 - 2) x W1 T)
    (HW1 : count3 W1 = 0)
    (HW1h : ∃ W1', W1 = D0 :: Dm :: W1')
    (HW1l : W1.length = 2 * (288 * 4 ^ j - 1) - 7)
    (W : List dg) (d : dg) (N R : ℕ)
    (HL : LevD (288 * 4 ^ j - 1) (768 * 4 ^ j - 1) W d N R) :
    Next (576 * 4 ^ j - 1) (1536 * 4 ^ j - 1) W d N R := by
  have HP0 := pow4_pos j
  have HPj := p4nat_ge j
  have EZ := p4nat j
  set m := 288 * 4 ^ j - 1
  have Lm1 : (De j ++ [D2]).length = m - 1 := by unfold De; simp; omega
  have LvD : lv (De j ++ [D2]) = 81 * (16 * (4 : ℤ) ^ j) - 2 := by
    unfold De
    have hassoc : (List.replicate (288 * 4 ^ j - 7 - j) Dm ++ [D0, D1, D1] ++
      List.replicate (j + 1) D2) ++ [D2] =
        List.replicate (288 * 4 ^ j - 7 - j) Dm ++ ([D0, D1, D1] ++ List.replicate (j + 2) D2) := by
      rw [← repeat_app1 D2 (j + 1)]; simp [List.append_assoc]
    rw [hassoc, lv_dm, lv_y2]
    have h79 : lv [D0, D1, D1] = 79 := rfl
    rw [h79, pow4_add j 2]
    have h16 : (4 : ℤ) ^ 2 = 16 := rfl
    rw [h16]; ring
  have WvD : 3 * wv (De j ++ [D2]) = 81 * (16 * (4 : ℤ) ^ j) - 2 - (4 : ℤ) ^ (m - 1) := by
    rw [wv_from_lv, LvD, Lm1]
  have ClsD : cls (De j ++ [D2]) = 2016 * 4 ^ j - 13 := by
    unfold De; simp only [cls_app, cls_dm, cls_rep2, cls, cl]; omega
  obtain ⟨k2, Hk2⟩ := count_to_top (De j) D2 (by
    have Hn : wv (De j ++ [D2]) ≤ -1 := by
      unfold De
      have hrep : 288 * 4 ^ j - 7 - j = (288 * 4 ^ j - 8 - j) + 1 := by omega
      rw [hrep, List.replicate_succ]
      exact wv_dm_neg _
    have := pow4_ge1 ((De j).length + 1)
    omega)
  have Lm2 : (De j).length = m - 2 := by simp at Lm1; omega
  rw [Lm2] at Hk2
  have HWX : 3 * wv (WXe j ++ [D2]) = 2 * (4 : ℤ) ^ (m - 1) - 2 * (m : ℤ) - 4 := by
    unfold WXe
    have hassoc : (List.replicate (288 * 4 ^ j - j - 6) D2 ++ [Dm] ++ List.replicate (j + 2) D2) ++
      [D2] =
        List.replicate (288 * 4 ^ j - j - 6) D2 ++ [Dm] ++ List.replicate (j + 3) D2 := by
      rw [← repeat_app1 D2 (j + 2)]; simp [List.append_assoc]
    rw [hassoc, wv_m_in]
    have hlen : 288 * 4 ^ j - j - 6 + 1 + (j + 3) = m - 1 := by omega
    rw [hlen]
    have A2 := all2_wv (m - 1)
    rw [pow4_add j 3]
    have h64 : (4 : ℤ) ^ 3 = 64 := rfl
    have Zm : (m : ℤ) = 288 * (4 : ℤ) ^ j - 1 := by omega
    omega
  rw [show 576 * 4 ^ j - 1 = 2 * m + 1 by
    omega, show 1536 * 4 ^ j - 1 = 2 * (768 * 4 ^ j - 1) + 1 by omega]
  apply level_step m (768 * 4 ^ j - 1) (192 * 4 ^ j - 1) (432 * 4 ^ j + 1) (864 * 4 ^ j - 4) 0 k2
    (REMe j) (De j) (WXe j) W1 D2
    (by omega) (by omega) (by omega) (by omega)
  · intro l n r
    have hm_sub : m - 2 = (288 * 4 ^ j - 5) + 2 := by omega
    have hn_add : n + (864 * 4 ^ j - 4) = 9 + n + 3 * (288 * 4 ^ j - 6) + 5 := by omega
    have hI_mul : 2 * (432 * 4 ^ j + 1) = 10 + (2 * (432 * 4 ^ j - 5) + 2) := by omega
    rw [hm_sub, hn_add, hI_mul, zeros_split 10, zeros_split (2 * (432 * 4 ^ j - 5)) 2]
    have h2 : (([0] : zF) ^ 2) +> r = [0, 0] +> r := rfl
    rw [h2]
    have hc := climb_startQ (TDig D2) [] (288 * 4 ^ j - 5) (l <~ (([1] : zF) ^ n))
      ((([0] : zF) ^ (2 * (432 * 4 ^ j - 5))) +> [0, 0] +> r) (Or.inl rfl) rfl
    dsimp only [List.nil_append] at hc
    follow hc
    rw [ones_sides]
    unfold REMe
    rw [Str_app_assoc]
    exact fire_even j l (9 + n) r
  · intro l0 r
    unfold REMe
    rw [Str_app_assoc, pow_zero_list, listblank_append_nil]
    have hrev : List.replicate (j + 1) D2 ++ [D1, D1, D0] ++
      List.replicate (288 * 4 ^ j - 7 - j) Dm = (De j).reverse := by
      unfold De; simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev]
    apply s1_low1
    · unfold De
      have hne : 288 * 4 ^ j - 7 - j = (288 * 4 ^ j - 8 - j) + 1 := by omega
      rw [hne, List.replicate_succ]; simp
    · unfold De; simp [count3_app, count3_repeatm, count3_repeat2, count3]
  · exact HWX
  · intro W0 d0 k l0 r HI Hd Hs Hl Hv
    unfold WXe at Hv ⊢
    exact HC_E (288 * 4 ^ j - j - 6) (j + 2) W0 d0 k l0 r HI Hd Hs (by omega) Hv
      (by rw [Hl, show m - 2 + 1 = m - 1 by omega]; unfold WXe at HWX; omega)
  · exact Lm2
  · unfold Inv ok De
    dsimp only [lowc]
    have hassoc : (List.replicate (288 * 4 ^ j - 7 - j) Dm ++ [D0, D1, D1] ++
      List.replicate (j + 1) D2) ++ [D3] =
        List.replicate (288 * 4 ^ j - 7 - j) Dm ++
          (D0 :: ([D1, D1] ++ (List.replicate (j + 1) D2 ++ [D3]))) := by
      simp [List.append_assoc]
    rw [hassoc, scan_dm0]
    dsimp only [List.cons_append, List.nil_append, scan]
    rw [scan_2s]
    decide
  · decide
  · exact Hk2
  · omega
  · have Zc : (cls (De j ++ [D2]) : ℤ) = 2016 * (4 : ℤ) ^ j - 13 := by omega
    have Zm2 : ((m - 2 : ℕ) : ℤ) = 288 * (4 : ℤ) ^ j - 3 := by omega
    rw [show m - 2 + 1 = m - 1 by omega, Zc, Zm2]
    omega
  · exact HG
  · exact HW1
  · exact HW1h
  · exact HW1l
  · exact HL

theorem stepE_all (j : ℕ) (W : List dg) (d : dg) (N R : ℕ)
    (HL : LevD (288 * 4 ^ j - 1) (768 * 4 ^ j - 1) W d N R) :
    Next (576 * 4 ^ j - 1) (1536 * 4 ^ j - 1) W d N R := by
  rcases even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht2 : t + t = 2 * t := by omega
    rw [ht2] at HL ⊢
    have P1 := p4nat_ge (2 * t)
    have PZ := p4nat (2 * t)
    set Rr := 144 * 4 ^ (2 * t) - t - 3
    have hRr_def : Rr = 144 * 4 ^ (2 * t) - t - 3 := rfl
    have EN : 288 * 4 ^ (2 * t) - 1 - 2 = 2 * Rr + 2 * t + 3 := by omega
    have EA : 288 * 4 ^ (2 * t) - 2 * t - 6 = 2 * Rr := by omega
    apply stepE (2 * t) ((zm Rr ++ [D1, D1] ++ zm t ++ [D0] ++ [D2, Dm, Dm]) ++ zm (Rr + t - 2) ++
      [D0])
    · intro l0 x T Hx
      unfold WXe
      rw [EN] at Hx ⊢
      rw [EA]
      apply glue KS KS1 KSs _ (List.replicate (2 * Rr) Dm ++
        LrE (2 * t + 1)) (2 * Rr + 2 * t + 3) x _ l0 T
      · unfold LrE
        have h_lone := lone_E (2 * Rr) (2 * t + 1)
        simp only [List.append_assoc] at h_lone ⊢
        rw [← h_lone]
        simpa [List.append_assoc] using lr_even (2 * Rr) (2 * t + 2)
      · unfold LrE
        simpa [List.append_assoc] using count3_W (2 * Rr) [D0, D1] (2 * t + 1) rfl
      · omega
      · exact Hx
      · have Hs := s3_Eodd t Rr (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by
          rw [pow4_add (2 * t) 1]
          have : (4 : ℤ) ^ 1 = 4 := rfl
          omega)
        simpa [List.append_assoc] using Hs
    · simp [count3_app, count3_zm, count3]
    · rw [show Rr = (Rr - 1) + 1 by omega, zm]; exact ⟨_, rfl⟩
    · simp [List.length_append, zm_length]; omega
    · exact HL
  · have P1 := p4nat_ge (2 * t + 1)
    have PZ := p4nat (2 * t + 1)
    set Rr := 144 * 4 ^ (2 * t + 1) - t - 4
    have hRr_def : Rr = 144 * 4 ^ (2 * t + 1) - t - 4 := rfl
    have EN : 288 * 4 ^ (2 * t + 1) - 1 - 2 = 2 * Rr + 2 * (t + 1) + 3 := by omega
    have EA : 288 * 4 ^ (2 * t + 1) - (2 * t + 1) - 6 = 2 * Rr + 1 := by omega
    apply stepE (2 * t + 1) ((zm Rr ++ [D0, D0, D2, Dm] ++ zm (t + 1 - 1) ++ [D0] ++
      [D2, Dm, Dm]) ++ zm (Rr + (t + 1) - 2) ++ [D0])
    · intro l0 x T Hx
      unfold WXe
      rw [EN] at Hx ⊢
      rw [EA, show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]
      apply glue KS KS1 KSs _ (List.replicate (2 * Rr + 1) Dm ++
        LrE (2 * (t + 1))) (2 * Rr + 2 * (t + 1) + 3) x _ l0 T
      · unfold LrE
        have h_lone := lone_E (2 * Rr + 1) (2 * (t + 1))
        simp only [List.append_assoc] at h_lone ⊢
        rw [← h_lone]
        simpa [List.append_assoc] using lr_even (2 * Rr + 1) (2 * (t + 1) + 1)
      · unfold LrE
        simpa [List.append_assoc] using count3_W (2 * Rr + 1) [D0, D1] (2 * (t + 1)) rfl
      · omega
      · exact Hx
      · have Hs := s3_Eeven (t + 1) Rr (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by omega) (by
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, pow4_add (2 * t + 1) 1]
          have : (4 : ℤ) ^ 1 = 4 := rfl
          omega)
        simpa [List.append_assoc] using Hs
    · simp [count3_app, count3_zm, count3]
    · rw [show Rr = (Rr - 1) + 1 by omega, zm]; exact ⟨_, rfl⟩
    · simp [List.length_append, zm_length]; omega
    · exact HL


def cO (j : ℕ) : List dg := [D2, D0, D0] ++ List.replicate j D2 ++ [D1]

omit S in
theorem cO_len (j : ℕ) : (cO j).length = j + 4 := by
  simp [cO]

omit S in
theorem cO_cls (j : ℕ) : cls (cO j) = 7 * j + 27 := by
  simp only [cO, cls_app, cls_rep2, cls, cl]; omega

omit S in
theorem cO_lv (j : ℕ) : lv (cO j ++ [D3]) = 2592 * (4 : ℤ) ^ j - 11 := by
  unfold cO
  have h_assoc : ([D2, D0, D0] ++ List.replicate j D2 ++ [D1]) ++ [D3] =
      [D2, D0, D0] ++ List.replicate j D2 ++ [D1, D3] := by simp [List.append_assoc]
  rw [h_assoc, lv_x3]
  have h160 : lv [D2, D0, D0] = 160 := by rfl
  rw [h160]; ring

omit S in
theorem cO_pos (j : ℕ) : ∀ x ∈ cO j, pos012 x := by
  intro x hx
  unfold cO at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl) | hx) | rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact pos012_repeat2 j x hx
  · exact Or.inr (Or.inl rfl)

omit S in
theorem count3_cO (j : ℕ) : count3 (cO j) = 0 := by
  unfold cO
  simp [count3_app, count3_repeat2, count3]

omit S in
theorem rev_cO (j : ℕ) : (cO j).reverse = D1 :: (List.replicate j D2 ++ [D0, D0, D2]) := by
  unfold cO
  simp [List.reverse_append, List.append_assoc]

omit S in
theorem lr_odd (A j : ℕ) :
    toks (List.replicate A Dm ++ [Dm, D2, Dm] ++ List.replicate j Dm) =
      2 :: (toks (List.replicate A D2 ++ [D1, D0] ++ List.replicate j D2) ++ [3]) := by
  rw [toks_app, toks_app, toks_app, toks_app]
  dsimp [toks, ta, tb]
  have h1 := toks_rep2 A
  have h2 := toks_rep3 j
  calc toks (List.replicate A Dm) ++ [2, 3, 3, 2, 2, 3] ++ toks (List.replicate j Dm)
    _ = (toks (List.replicate A Dm) ++ [2]) ++ [3, 3, 2, 2] ++ (3 :: toks (List.replicate j Dm)) :=
      by simp [List.append_assoc]
    _ = (2 :: toks (List.replicate A D2)) ++ [3, 3, 2, 2] ++ (toks (List.replicate j D2) ++ [3]) :=
      by rw [← h1, h2]
    _ = 2 :: ((toks (List.replicate A D2) ++ [3, 3, 2, 2] ++ toks (List.replicate j D2)) ++ [3]) :=
      by simp [List.append_assoc]

omit S in
theorem lone_O (A j : ℕ) :
    List.replicate A Dm ++ [Dm, D2, Dm] ++ List.replicate j Dm =
      (List.replicate (A + 1) Dm ++ [D2] ++ List.replicate j Dm) ++ [Dm] := by
  have hj : Dm :: List.replicate j Dm = List.replicate j Dm ++ [Dm] := by
    rw [← List.replicate_succ, ← repeat_app1 Dm j]
  rw [← repeat_app1 Dm A]
  simp [List.append_assoc, hj]

omit S in
theorem wv_10_in (A C : ℕ) :
    wv (List.replicate A D2 ++ [D1, D0] ++ List.replicate C D2) =
      wv (List.replicate (A + 2 + C) D2) - 6 * (4 : ℤ) ^ C := by
  induction A with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons_append, Nat.zero_add]
    rw [show 2 + C = C + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rw [wv_cons D1, wv_cons D0, wv_cons D2, wv_cons D2]
    simp only [List.length_cons, List.length_replicate, pow_succ, dv]
    ring
  | succ A ih =>
    have h1 : List.replicate (A + 1) D2 ++ [D1, D0] ++ List.replicate C D2 =
        D2 :: (List.replicate A D2 ++ [D1, D0] ++ List.replicate C D2) := by
      simp [List.replicate_succ]
    have h2 : List.replicate (A + 1 + 2 + C) D2 = D2 :: List.replicate (A + 2 + C) D2 := by
      rw [show A + 1 + 2 + C = (A + 2 + C) + 1 by omega, List.replicate_succ]
    rw [h1, h2, wv_cons D2, wv_cons D2, ih]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, dv]
    ring

theorem fire_odd (j : ℕ) (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (U (576 * 4 ^ j - 5) 0 ++
      [Dm]) D2 ((([0] : zF) ^ (2 * (864 * 4 ^ j - 7))) +> [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 3 * (576 * 4 ^ j - 5) + 2)) +> OVT +>
        Ercat (List.replicate j D2 ++ [D0, D0, D2] ++ List.replicate (576 * 4 ^ j - 7 - j) Dm) +>
          Er' D2 +> [1, 1, 1, 1, 1, 1, 1] +> r) := by
  have hP := pow4_pos j
  have hZ := p4nat j
  have hdt : dtop (TDig D2) := Or.inl rfl
  obtain ⟨L', d0', K, hR, hI', hd', _⟩ :=
    vrun_exists hdt (864 * 4 ^ j - 7) [Dm] D2 inv_m2 (by decide) ⟨Dm, List.mem_singleton.mpr rfl, by
      decide⟩
  have hPge := p4nat_ge j
  obtain ⟨hEL, rfl, hlen, hcl⟩ := vrun_top hR hI' hd' (cO_pos j)
    (by rw [cO_lv, ← hZ]; push_cast; omega)
    (by rw [cO_len, pow_add, ← hZ]; have : (4 : ℤ) ^ 4 = 256 := rfl; omega)
  rw [cO_len, cO_cls] at hcl
  rw [cO_len] at hEL hlen
  have hEK : K = 576 * 4 ^ j - 5 := by omega
  subst hEK
  follow (vlift hR hdt (576 * 4 ^ j - 5) (l <~ (([1] : zF) ^ n)) ([0, 0] +> r) (by omega))
  have hsub : 576 * 4 ^ j - 5 - (576 * 4 ^ j - 5) = 0 := by omega
  rw [hsub, hEL]
  set e := (576 * 4 ^ j - 5) + 1 - (j + 4)
  set X := List.replicate e Dm ++ cO j
  have hX : count3 X = 0 := by simp [X, count3_app, count3_repeatm, count3_cO]
  set rout := List.replicate j D2 ++ [D0, D0, D2] ++ List.replicate (576 * 4 ^ j - 7 - j) Dm
  have hEX : X.reverse ++ [Dm] = D1 :: rout := by
    have he1 : 576 * 4 ^ j - 7 - j = e + 1 := by omega
    simp only [X, rout, he1, ← repeat_app1 Dm e, List.reverse_append, List.reverse_replicate,
      rev_cO,
      List.cons_append, List.append_assoc]
  have R1 : RP (TDig D2) [] (D3 :: X) [] (TDig D3) (D1 :: rout) := by
    apply RP.RP_top
    rw [← hEX]
    exact rp_copy (TDig D3) X hX [Dm]
  change (RecT (l <~ (([1] : zF) ^ n) <~
    (([1] : zF) ^ (3 * (576 * 4 ^ j - 5)))) (TDig D2) (D3 :: X) D3 ([0, 0] +> r)) ==>* _
  rw [ones_join]
  follow (recT_trans_ovf l (n + 3 * (576 * 4 ^ j - 5)) (TDig D2) D3 X [] D1 D2 rout 0 r
    (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) R1 rfl)
  have h_add : 0 + (2 + (n + 3 * (576 * 4 ^ j - 5))) = n + 3 * (576 * 4 ^ j - 5) + 2 := by omega
  rw [h_add]

theorem s3_Oeven (t R : ℕ) (l0 rest : side)
    (ht : 1 ≤ t) (hR : 2 * t + 11 ≤ R)
      (hN : ((2 * R + 2 * t + 1 : ℕ) : ℤ) ≤ 36 * (4 : ℤ) ^ (2 * t)) :
    S3run l0 (List.replicate (2 * R) Dm ++ LrO (2 * t) ++ [D2]) (2 * R + 2 * t + 1)
      ((zm (R - 1) ++ [D0, D0, Dm, Dm] ++ zm (t - 1) ++ [D0] ++ [D2, Dm, Dm]) ++ zm (R + t - 3) ++
        [D0]) rest := by
  set p := 2 * t
  set N := 2 * R + p + 1
  have LZ : (LrO p ++ [D2]).length = p + 2 := by unfold LrO; simp
  have HlX : (LrO p ++ [D1]).length = (LrO p ++ [D2]).length := by simp
  have EL := lv_LrO p
  have HA := pow4_ge1 p
  have EX2 : lv ((LrO p ++ [D1]) ++ [D2]) = 144 * (4 : ℤ) ^ p + 34 := by
    rw [lv_snoc, lv_snoc, EL]; dsimp only [dv]; ring
  have EG2 : lv (gw ((LrO p ++ [D1]) ++ [D1]) 2) = 576 * (4 : ℤ) ^ p + 133 := by
    rw [lv_gw _ 2 (by omega), EL]; dsimp; ring
  have PN : 4096 * (4 : ℤ) ^ p ≤ (4 : ℤ) ^ (N - 1) := by
    have hmono := pow4_mono (p + 6) (N - 1) (by omega)
    rw [pow4_add p 6] at hmono
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R) Dm ++ LrO p ++ [D2] =
      List.replicate (2 * R) Dm ++ (LrO p ++ [D2]) := by simp [List.append_assoc]
  have hsub3 : R + t - 3 = R + t - 1 - 2 := by omega
  rw [hassoc_in, hsub3]
  apply s3_skel (2 * R) (LrO p ++ [D2]) (LrO p ++ [D1]) N (R - 1) (R + t - 1)
    (zm (R - 1) ++ [D0, D0, Dm, Dm] ++ zm (t - 1) ++ [D0] ++ [D2, Dm, Dm]) l0 rest
    (by omega) HlX (by omega) (by omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R - 1) (LrO p) (by omega) (scan_LrO p))
    (lv_restart_rel (LrO p))
    (by
      rw [List.append_assoc, scan_app]
      have hsc : scan false (LrO p) = some true := by
        unfold LrO p
        rw [show 2 * t = (2 * t - 1) + 1 by omega, List.replicate_succ]
        dsimp only [List.cons_append, List.nil_append, scan]
        exact scan_dms1 (2 * t - 1)
      rw [hsc]; rfl)
    (by omega) (by rw [HlX, LZ]; omega) (by omega) (by omega) (by omega) (by omega)
    (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : N - (R - 1) + 1 = R + 2 * t + 3 := by omega
  have h2 : R + 2 * t + 3 - (R + t - 1) = t + 4 := by omega
  rw [h1, h2]
  have CL : (SG (R + 2 * t + 3) (t + 4)).length =
      6 + 2 * (4 ^ (R + 2 * t + 3) - 1) +
        (6 + 2 * (4 ^ (R + 2 * t + 2) - 1) +
          ((SG (2 * (t - 1) + (R - 1) + 4) (t - 1 + 1)).length + (SG (R + t - 1 + 2) 2).length)) :=
            by
    rw [show t + 4 = (((t - 1 + 1) + 2) + 1) + 1 by
      omega, SG_len, SG_len, SG_split_len _ (t - 1 + 1) 2]
    rw [show R + 2 * t + 3 - 1 - 1 = 2 * (t - 1) + (R - 1) + 4 by omega]
    rw [show R + 2 * t + 3 - 1 = R + 2 * t + 2 by omega]
    rw [show 2 * (t - 1) + (R - 1) + 4 - (t - 1 + 1) = R + t - 1 + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [] D2 (2 * t) (R - 1) 1 (R + 2 * t + 3) B d l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 2) - 1))) +>
      SG (R + 2 * t + 1) t +> SG (R + 2 * t + 1 - t) 2 +> tail)
    (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have EW : zm (R - 1) ++ [D0] ++ List.replicate 1 Dm ++ [] ++ [D2] ++ List.replicate (2 * t) Dm ++
    [D1, D1] ++ List.replicate (R - 1 - 1) D2 =
      zm R ++ LrO (2 * t) ++ [D1, D1] ++ List.replicate (R - 2) D2 := by
    rw [zm_pred R (by omega), show R - 1 - 1 = R - 2 by omega]
    unfold LrO; simp [List.replicate, List.append_assoc]
  rw [EW] at S1 C1
  obtain ⟨R2, S2, C2⟩ := oe_a (2 * t) R (l0' <~ (([1] : zF) ^ R1))
    (SG (R + 2 * t + 1) t +> SG (R + 2 * t + 1 - t) 2 +> tail) (by omega)
  have HQ0 : count3 (zm (R - 1) ++ [D0, D0, Dm, Dm]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R3, S3, C3⟩ := tinner (zm (R - 1) ++ [D0, D0, Dm, Dm]) HQ0 (t - 1) 0 (R - 1)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) (SG (R + 2 * t + 1 - t) 2 +> tail)
    (by have := pow4_ge (R - 1 + 1); omega)
  have HQ1 : count3 ((zm (R - 1) ++ [D0, D0, Dm, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) = 0 := by
    simp [count3_app, count3_zm, count3]
  obtain ⟨R4, S4, C4⟩ :=
    ttail ((zm (R - 1) ++ [D0, D0, Dm, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) D1 (R + t - 1)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2) <~ (([1] : zF) ^ R3)) tail HQ1
    (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R3 + R2 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 2 * t + 3) (t + 4) +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 3) - 1))) +>
          ([1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 2 * t + 2) - 1))) +>
            (SG (R + 2 * t + 1) t +> SG (R + 2 * t + 1 - t) 2 +> tail)))) := by
      rw [show t + 4 = ((t + 2) + 1) + 1 by omega, SG_S, SG_S]
      rw [show R + 2 * t + 3 - 1 - 1 = R + 2 * t + 1 by omega]
      rw [show R + 2 * t + 3 - 1 = R + 2 * t + 2 by omega]
      rw [SG_split _ t 2]
    rw [hSG_init]
    follow S1
    follow S2
    have hw3 : zm (R - 1) ++ [D0, D0] ++ List.replicate (2 * t + 1) Dm ++ [D1, D1] ++
      List.replicate (R - 1) D2 =
        (zm (R - 1) ++ [D0, D0, Dm, Dm]) ++ zm 0 ++ List.replicate (2 * (t - 1) + 1) Dm ++
          [D1, D1] ++ List.replicate (R - 1) D2 := by
      rw [show 2 * t + 1 = ((2 * (t - 1) + 1) + 1) + 1 by
        omega, List.replicate_succ, List.replicate_succ]
      simp [zm, List.append_assoc]
    have hSG3 : SG (R + 2 * t + 1) t = SG (2 * (t - 1) + (R - 1) + 4) (t - 1 + 1) := by
      congr 1 <;> omega
    rw [hw3, hSG3]
    follow S3
    have hw4 : (zm (R - 1) ++ [D0, D0, Dm, Dm]) ++ zm (0 + (t - 1)) ++ [D0] ++ [D1, D1] ++
      List.replicate (R - 1 + (t - 1 + 1)) D2 =
        ((zm (R - 1) ++ [D0, D0, Dm, Dm]) ++ zm (0 + (t - 1)) ++ [D0]) ++ [D1] ++ [D1] ++
          List.replicate (R + t - 1) D2 := by
      rw [show R - 1 + (t - 1 + 1) = R + t - 1 by omega]; simp [List.append_assoc]
    have hSG4 : SG (R + 2 * t + 1 - t) 2 = SG (R + t - 1 + 2) 2 := by congr 1; omega
    rw [hw4, hSG4]
    follow S4
    dsimp only [sc]; rw [Nat.zero_add]
    rw [ones_sides, ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]; rw [show R - 1 + (t - 1 + 1) = R + t - 1 by omega] at C3
    unfold LrO at C1 C2
    cz_all; omega

def REMo (j : ℕ) : zF :=
    Ercat (List.replicate j D2 ++ [D0, D0, D2] ++ List.replicate (576 * 4 ^ j - 7 - j) Dm) ++
      Er' D2 ++ [1, 1, 1, 1, 1, 1, 1]
def Do (j : ℕ) : List dg :=
    List.replicate (576 * 4 ^ j - 7 - j) Dm ++ [D2, D0, D0] ++ List.replicate (j + 1) D2
def WXo (j : ℕ) : List dg :=
    List.replicate (576 * 4 ^ j - j - 7) D2 ++ [D1, D0] ++ List.replicate (j + 2) D2

theorem stepO (j : ℕ) (W1 : List dg)
    (HG : ∀ (l0 : side) (x : ℕ) (T : side),
      x + 3 * (576 * 4 ^ j - 1 - 2) + 3 = 2 * (4 ^ (576 * 4 ^ j - 1 - 2 + 1) - 4) →
      Glued KS l0 (WXo j) (576 * 4 ^ j - 1 - 2) x W1 T)
    (HW1 : count3 W1 = 0)
    (HW1h : ∃ W1', W1 = D0 :: Dm :: W1')
    (HW1l : W1.length = 2 * (576 * 4 ^ j - 1) - 7)
    (W : List dg) (d : dg) (N R : ℕ)
    (HL : LevD (576 * 4 ^ j - 1) (1536 * 4 ^ j - 1) W d N R) :
    Next (288 * 4 ^ (j + 1) - 1) (768 * 4 ^ (j + 1) - 1) W d N R := by
  have HP0 := pow4_pos j
  have HPj := p4nat_ge j
  have EZ := p4nat j
  set m := 576 * 4 ^ j - 1
  have Lm1 : (Do j ++ [D0]).length = m - 1 := by unfold Do; simp; omega
  have LvD : lv (Do j ++ [D0]) = 2592 * (4 : ℤ) ^ j - 8 := by
    unfold Do
    have hassoc : (List.replicate (576 * 4 ^ j - 7 - j) Dm ++ [D2, D0, D0] ++
      List.replicate (j + 1) D2) ++ [D0] =
        List.replicate (576 * 4 ^ j - 7 - j) Dm ++
          (([D2, D0, D0] ++ List.replicate (j + 1) D2) ++ [D0]) := by
      simp [List.append_assoc]
    rw [hassoc, lv_dm, lv_snoc, lv_y2]
    have h160 : lv [D2, D0, D0] = 160 := rfl
    dsimp only [dv]
    rw [h160, pow4_S j]
    ring
  have WvD : 3 * wv (Do j ++ [D0]) = 2592 * (4 : ℤ) ^ j - 8 - (4 : ℤ) ^ (m - 1) := by
    rw [wv_from_lv, LvD, Lm1]
  have ClsD : cls (Do j ++ [D0]) = 4032 * 4 ^ j - 17 := by
    unfold Do; simp only [cls_app, cls_dm, cls_rep2, cls, cl]; omega
  obtain ⟨k2, Hk2⟩ := count_to_top (Do j) D0 (by
    have Hn : wv (Do j ++ [D0]) ≤ -1 := by
      unfold Do
      have hrep : 576 * 4 ^ j - 7 - j = (576 * 4 ^ j - 8 - j) + 1 := by omega
      rw [hrep, List.replicate_succ]
      exact wv_dm_neg _
    have := pow4_ge1 ((Do j).length + 1)
    omega)
  have Lm2 : (Do j).length = m - 2 := by simp at Lm1; omega
  rw [Lm2] at Hk2
  have HWX : 3 * wv (WXo j ++ [D2]) = 2 * (4 : ℤ) ^ (m - 1) - 2 * (m : ℤ) - 4 := by
    unfold WXo
    have hassoc : (List.replicate (576 * 4 ^ j - j - 7) D2 ++ [D1, D0] ++
      List.replicate (j + 2) D2) ++ [D2] =
        List.replicate (576 * 4 ^ j - j - 7) D2 ++ [D1, D0] ++ List.replicate (j + 3) D2 := by
      rw [← repeat_app1 D2 (j + 2)]; simp [List.append_assoc]
    rw [hassoc, wv_10_in]
    have hlen : 576 * 4 ^ j - j - 7 + 2 + (j + 3) = m - 1 := by omega
    rw [hlen]
    have A2 := all2_wv (m - 1)
    rw [pow4_add j 3]
    have h64 : (4 : ℤ) ^ 3 = 64 := rfl
    have Zm : (m : ℤ) = 576 * (4 : ℤ) ^ j - 1 := by omega
    omega
  rw [show 288 * 4 ^ (j + 1) - 1 = 2 * m + 1 by rw [Nat.pow_succ]; omega,
      show 768 * 4 ^ (j + 1) - 1 = 2 * (1536 * 4 ^ j - 1) + 1 by rw [Nat.pow_succ]; omega]
  apply level_step m (1536 * 4 ^ j - 1) (384 * 4 ^ j - 1) (864 * 4 ^ j - 1) (1728 * 4 ^ j - 4) 0 k2
    (REMo j) (Do j) (WXo j) W1 D0
    (by omega) (by omega) (by omega) (by omega)
  · intro l n r
    have hm_sub : m - 2 = (576 * 4 ^ j - 5) + 2 := by omega
    have hn_add : n + (1728 * 4 ^ j - 4) = 9 + n + 3 * (576 * 4 ^ j - 5) + 2 := by omega
    have hI_mul : 2 * (864 * 4 ^ j - 1) = 10 + (2 * (864 * 4 ^ j - 7) + 2) := by omega
    rw [hm_sub, hn_add, hI_mul, zeros_split 10, zeros_split (2 * (864 * 4 ^ j - 7)) 2]
    have h2 : (([0] : zF) ^ 2) +> r = [0, 0] +> r := rfl
    rw [h2]
    have hc := climb_startQ (TDig D2) [] (576 * 4 ^ j - 5) (l <~ (([1] : zF) ^ n))
      ((([0] : zF) ^ (2 * (864 * 4 ^ j - 7))) +> [0, 0] +> r) (Or.inl rfl) rfl
    dsimp only [List.nil_append] at hc
    follow hc
    rw [ones_sides]
    unfold REMo
    rw [List.append_assoc, Str_app_assoc, Str_app_assoc]
    exact fire_odd j l (9 + n) r
  · intro l0 r
    unfold REMo
    rw [Str_app_assoc, pow_zero_list, listblank_append_nil]
    have hrev : Ercat (List.replicate j D2 ++ [D0, D0, D2] ++
      List.replicate (576 * 4 ^ j - 7 - j) Dm) ++ Er' D2 = Ercat (Do j).reverse := by
      unfold Do; rw [← repeat_app1 D2 j];
      simp [List.reverse_append, List.reverse_replicate, Ercat, List.append_assoc]
    rw [hrev]
    apply s1_m1
    · unfold Do
      have hne : 576 * 4 ^ j - 7 - j = (576 * 4 ^ j - 8 - j) + 1 := by omega
      rw [hne, List.replicate_succ]; simp
    · unfold Do; simp [count3_app, count3_repeatm, count3_repeat2, count3]
  · exact HWX
  · intro W0 d0 k l0 r HI Hd _ Hl Hv
    apply HC_O (WXo j) W0 d0 k l0 r HI Hd
    · intro w hw
      unfold WXo at hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ((hw | (rfl | rfl)) | hw) | rfl
      · exact pos012_repeat2 _ w hw
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact pos012_repeat2 _ w hw
      · exact Or.inr (Or.inr rfl)
    · unfold WXo; simp [Hl]; omega
    · exact Hv
    · rw [Hl, show m - 2 + 1 = m - 1 by omega]; omega
  · exact Lm2
  · unfold Inv
    dsimp only [lowc]
    obtain ⟨s', Es⟩ := scan_3free false (Do j ++ [D0]) (by
      unfold Do; simp [count3_app, count3_repeatm, count3_repeat2, count3])
    unfold ok; simp [Es]
  · decide
  · exact Hk2
  · omega
  · have Zc : (cls (Do j ++ [D0]) : ℤ) = 4032 * (4 : ℤ) ^ j - 17 := by omega
    have Zm2 : ((m - 2 : ℕ) : ℤ) = 576 * (4 : ℤ) ^ j - 3 := by omega
    rw [show m - 2 + 1 = m - 1 by omega, Zc, Zm2]
    omega
  · exact HG
  · exact HW1
  · exact HW1h
  · exact HW1l
  · exact HL

theorem stepO_all (j : ℕ) (W : List dg) (d : dg) (N R : ℕ)
    (HL : LevD (576 * 4 ^ j - 1) (1536 * 4 ^ j - 1) W d N R) :
    Next (288 * 4 ^ (j + 1) - 1) (768 * 4 ^ (j + 1) - 1) W d N R := by
  rcases even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht2 : t + t = 2 * t := by omega
    rw [ht2] at HL ⊢
    have P1 := p4nat_ge (2 * t)
    have PZ := p4nat (2 * t)
    set Rr := 288 * 4 ^ (2 * t) - t - 3
    have hRr_def : Rr = 288 * 4 ^ (2 * t) - t - 3 := rfl
    have EN : 576 * 4 ^ (2 * t) - 1 - 2 = 2 * Rr + 2 * (t + 1) + 1 := by omega
    have EA : 576 * 4 ^ (2 * t) - 2 * t - 7 = 2 * Rr - 1 := by omega
    apply stepO (2 * t) ((zm (Rr - 1) ++ [D0, D0, Dm, Dm] ++ zm (t + 1 - 1) ++ [D0] ++
      [D2, Dm, Dm]) ++ zm (Rr + (t + 1) - 3) ++ [D0])
    · intro l0 x T Hx
      unfold WXo
      rw [EN] at Hx ⊢
      rw [EA, show 2 * t + 2 = 2 * (t + 1) by omega]
      apply glue KS KS1 KSs _ (List.replicate (2 * Rr - 1 + 1) Dm ++
        LrO (2 * (t + 1))) (2 * Rr + 2 * (t + 1) + 1) x _ l0 T
      · unfold LrO
        have h_lone := lone_O (2 * Rr - 1) (2 * (t + 1))
        simp only [List.append_assoc] at h_lone ⊢
        rw [← h_lone]
        simpa [List.append_assoc] using lr_odd (2 * Rr - 1) (2 * (t + 1))
      · unfold LrO
        simpa [List.append_assoc] using count3_W (2 * Rr - 1 + 1) [D2] (2 * (t + 1)) rfl
      · omega
      · exact Hx
      · have Hs := s3_Oeven (t + 1) Rr (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by omega) (by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow4_add (2 * t) 2]
          have : (4 : ℤ) ^ 2 = 16 := rfl
          omega)
        rw [show 2 * Rr - 1 + 1 = 2 * Rr by omega]
        simpa [List.append_assoc] using Hs
    · simp [count3_app, count3_zm, count3]
    · rw [show Rr - 1 = (Rr - 1 - 1) + 1 by omega, zm]; exact ⟨_, rfl⟩
    · simp [List.length_append, zm_length]; omega
    · exact HL
  · have P1 := p4nat_ge (2 * t + 1)
    have PZ := p4nat (2 * t + 1)
    set Rr := 288 * 4 ^ (2 * t + 1) - t - 4
    have hRr_def : Rr = 288 * 4 ^ (2 * t + 1) - t - 4 := rfl
    have EN : 576 * 4 ^ (2 * t + 1) - 1 - 2 = 2 * Rr + 2 * (t + 1) + 3 := by omega
    have EA : 576 * 4 ^ (2 * t + 1) - (2 * t + 1) - 7 = 2 * Rr := by omega
    apply stepO (2 * t + 1) ((zm Rr ++ [D0, D2] ++ zm (t + 1) ++ [D0] ++ [D2, Dm, Dm]) ++
      zm (Rr + (t + 1) - 2) ++ [D0])
    · intro l0 x T Hx
      unfold WXo
      rw [EN] at Hx ⊢
      rw [EA, show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]
      apply glue KS KS1 KSs _ (List.replicate (2 * Rr + 1) Dm ++
        LrO (2 * (t + 1) + 1)) (2 * Rr + 2 * (t + 1) + 3) x _ l0 T
      · unfold LrO
        have h_lone := lone_O (2 * Rr) (2 * (t + 1) + 1)
        simp only [List.append_assoc] at h_lone ⊢
        rw [← h_lone]
        simpa [List.append_assoc] using lr_odd (2 * Rr) (2 * (t + 1) + 1)
      · unfold LrO
        simpa [List.append_assoc] using count3_W (2 * Rr + 1) [D2] (2 * (t + 1) + 1) rfl
      · omega
      · exact Hx
      · have Hs := s3_Oodd (t + 1) Rr (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by
          rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow4_add (2 * t + 1) 2]
          have : (4 : ℤ) ^ 2 = 16 := rfl
          omega)
        simpa [List.append_assoc] using Hs
    · simp [count3_app, count3_zm, count3]
    · rw [show Rr = (Rr - 1) + 1 by omega, zm]; exact ⟨_, rfl⟩
    · simp [List.length_append, zm_length]; omega
    · exact HL


omit S in
theorem count3_rev (l : List dg) : count3 l.reverse = count3 l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.reverse_cons, count3_app, ih]
    cases d <;> simp [count3]

theorem fire17 (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (List.replicate 15 D2) D1 ((([0] : zF) ^ (2 * 26)) +>
      [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 50)) +> OVT +> Ercat ([D0, D0] ++ List.replicate 13 Dm) +>
        Zl D3 +> r) := by
  follow (incs_sound 1000 26 (TDig D2) (List.replicate 15 D2) D1 (([1] : zF) ^ 51) (TDig D3)
    (List.replicate 13 Dm ++ [D0, D0]) D3 (l <~ (([1] : zF) ^ n)) ([0, 0] +> r) (by decide))
  rw [ones_join, show n + 51 = (n + 50) + 1 by omega, ← ones_join]
  follow (recT_ovf l (n + 50) (List.replicate 13 Dm ++ [D0, D0]) D3 r (Or.inr rfl))
  rfl

theorem fire35 (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (List.replicate 33 D2) D1 ((([0] : zF) ^ (2 * 54)) +>
      [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 104)) +> OVT +> Ercat ([Dm, D2] ++ List.replicate 31 Dm) +>
        Zl D3 +> r) := by
  follow (incs_sound 1000 54 (TDig D2) (List.replicate 33 D2) D1 (([1] : zF) ^ 105) (TDig D3)
    (List.replicate 31 Dm ++ [D2, Dm]) D3 (l <~ (([1] : zF) ^ n)) ([0, 0] +> r) (by decide))
  rw [ones_join, show n + 105 = (n + 104) + 1 by omega, ← ones_join]
  follow (recT_ovf l (n + 104) (List.replicate 31 Dm ++ [D2, Dm]) D3 r (Or.inr rfl))
  rfl

theorem fire71 (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (List.replicate 69 D2) D1 ((([0] : zF) ^ (2 * 108)) +>
      [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 212)) +> OVT +> Ercat ([D1, D1, D0] ++ List.replicate 66 Dm) +>
        Zl D1 +> r) := by
  follow (incs_sound 1000 108 (TDig D2) (List.replicate 69 D2) D1 (([1] : zF) ^ 213) (TDig D3)
    (List.replicate 66 Dm ++ [D0, D1, D1]) D1 (l <~ (([1] : zF) ^ n)) ([0, 0] +> r) (by decide))
  rw [ones_join, show n + 213 = (n + 212) + 1 by omega, ← ones_join]
  follow (recT_ovf l (n + 212) (List.replicate 66 Dm ++ [D0, D1, D1]) D1 r (Or.inl rfl))
  rfl

set_option maxRecDepth 200000 in
theorem fire143 (l : side) (n : ℕ) (r : side) :
    (RecT (l <~ (([1] : zF) ^ n)) (TDig D2) (List.replicate 141 D2) D1 ((([0] : zF) ^ (2 * 214)) +>
      [0, 0] +> r)) ==>*
      (l <⟪S.SA⟫ (([0] : zF) ^ (n + 428)) +> OVT +> Ercat ([D0, D2] ++ List.replicate 138 Dm) +>
        Er' D0 +> [1, 1, 1, 1, 1, 1, 1] +> r) := by
  follow (incs_sound 1000 214 (TDig D2) (List.replicate 141 D2) D1 (([1] : zF) ^ 426) (TDig D2)
    (D3 :: List.replicate 137 Dm ++ [D2, D0, Dm]) D3 (l <~ (([1] : zF) ^ n)) ([0, 0] +>
      r) (by decide))
  rw [ones_join]
  have hR : RP (TDig D2) [] (D3 :: List.replicate 137 Dm ++
    [D2, D0, Dm]) [] (TDig D3) (Dm :: [D0, D2] ++ List.replicate 138 Dm) :=
    rpf_sound 1000 (TDig D2) [] (D3 :: List.replicate 137 Dm ++
      [D2, D0, Dm]) [] (TDig D3) (Dm :: [D0, D2] ++ List.replicate 138 Dm) (by decide)
  follow (recT_trans_ovf l (n + 426) (TDig D2) D3 (List.replicate 137 Dm ++
    [D2, D0, Dm]) [] Dm D0 ([D0, D2] ++ List.replicate 138 Dm) 0 r
    (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) hR rfl)
  have h_add : 0 + (2 + (n + 426)) = n + 428 := by omega
  rw [h_add]

theorem s1_z3 (l0 : side) (tp : top) (ws : List dg) (d0 d1 : dg) (rest : List dg) (r : side)
    (hd1 : d1 = D0 ∨ d1 = D2) (h3 : count3 rest = 0) :
    (RecT l0 tp ws d0 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat (d1 :: rest) +> Zl D3 +>
      r)) ==>*
      (RecT (S2L l0 tp ws d0) TLone (rest.reverse ++ [sc d1]) D0 r) := by
  rw [← List.reverse_reverse (d1 :: rest)]
  have h3' : count3 (d1 :: rest).reverse = 0 := by
    rw [count3_rev]; rcases hd1 with rfl | rfl <;> exact h3
  follow (s1_open l0 tp ws d0 (d1 :: rest).reverse (Zl D3 +> r) (rev_cons_nn d1 rest))
  follow (rpass (S2L l0 tp ws d0) ([1, 1] +> Zl D3 +>
    r) (rp_copy TLone (d1 :: rest).reverse h3' []))
  rw [List.append_nil, List.reverse_reverse, List.reverse_cons]
  dsimp only [Zl]
  rw [decstack_app]
  follow (exit3 d1 (decstack rest.reverse (S2L l0 tp ws d0 <~ [] <~ TB TLone)) r hd1)
  unfold RecT
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rcases hd1 with rfl | rfl <;> dsimp only [sc]
  · change (decstack rest.reverse (S2L l0 tp ws d0 <~ TB TLone) <~ [1] <~ Rl D1 <~ Rl D0 <~
      [1, 0] ⟪C⟫> r) ==>* _
    rw [dec_l, TB_base TLone _ tblone, List.reverse_reverse]
    rfl
  · change (decstack rest.reverse (S2L l0 tp ws d0 <~ TB TLone) <~ [1] <~ Rl D3 <~ Rl D0 <~
      [1, 0] ⟪C⟫> r) ==>* _
    rw [dec_l, TB_base TLone _ tblone, List.reverse_reverse]
    rfl

theorem s1_z3t (l0 : side) (tp : top) (ws : List dg) (d0 d1 e : dg) (rest : List dg) (r : side)
    (hde : (d1 = Dm ∧ e = D0) ∨ (d1 = D1 ∧ e = D2)) (h3 : count3 rest = 0) :
    (RecT l0 tp ws d0 ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat (d1 :: rest) +> Zl D3 +>
      r)) ==>*
      (RecT (S2L l0 tp ws d0 <~ [1, 1, 1]) TLone (rest.reverse ++ [e]) D0 r) := by
  rw [← List.reverse_reverse (d1 :: rest)]
  have h3' : count3 (d1 :: rest).reverse = 0 := by
    rw [count3_rev]; rcases hde with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact h3
  have h3e : count3 (e :: rest).reverse = 0 := by
    rw [count3_rev]; rcases hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact h3
  follow (s1_open l0 tp ws d0 (d1 :: rest).reverse (Zl D3 +> r) (rev_cons_nn d1 rest))
  follow (rpass (S2L l0 tp ws d0) ([1, 1] +> Zl D3 +>
    r) (rp_copy TLone (d1 :: rest).reverse h3' []))
  rw [List.append_nil, List.reverse_reverse, List.reverse_cons]
  dsimp only [Zl]
  rw [decstack_app]
  follow (trig d1 e (decstack rest.reverse (S2L l0 tp ws d0 <~ [] <~ TB TLone)) r hde)
  follow (back TLone rest.reverse (S2L l0 tp ws d0 <~ []) e ([1, 1, 1, 1, 1, 1, 1] +>
    r) (Or.inr (Or.inr rfl)))
  rw [List.reverse_reverse]
  have hEr : Ercat rest +> Er' e +> [1, 1, 1, 1, 1, 1, 1] +> r =
      Ercat ((e :: rest).reverse).reverse +> [1, 1, 1, 1, 1, 1, 1] +> r := by
    rw [List.reverse_reverse]; dsimp only [Ercat]; rw [Str_app_assoc]
  rw [hEr, dec_inputB _ _ (rev_cons_nn e rest)]
  follow (rpass (S2L l0 tp ws d0 <~ [] <~ [1, 1, 1]) ([1, 1] +> [1, 1, 1, 1, 1, 1, 1] +>
    r) (rp_copy TLone (e :: rest).reverse h3e []))
  rw [List.append_nil, List.reverse_reverse]
  follow
    (S.exitT (decstack (e :: rest).reverse (S2L l0 tp ws d0 <~ [] <~ [1, 1, 1] <~ [] <~
      TB TLone)) r)
  change (decstack (e :: rest).reverse (S2L l0 tp ws d0 <~ [1, 1, 1] <~ TB TLone) <~ [1] <~
    Rl D0 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ tblone, List.reverse_reverse]
  unfold RecT
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rfl

theorem back' (tp : top) (ds : List dg) (W R : side) (htp : topok tp) :
    (decstack ds (W <~ TB tp) <~ [1] ⟪S.SA⟫> [0, 0, 0, 0] +> R) ==>*
      (W <~ [1, 1, 1] <~ TB tp ⟪C⟫> [1, 1] +> Ercat ds.reverse +> R) := by
  rw [dec_l, TB_base tp W (topok_tb tp htp)]
  follow (erases ds.reverse (base tp W) R)
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB tp W (Ercat ds.reverse +> R) htp)
  rfl

theorem restart17 (W'' : List dg) (l0 r : side) (h3 : count3 W'' = 0) :
    (lstack (W'' ++ [D0, D1]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~
      [1, 1, 1] ⟪S.SA⟫> (([0] : zF) ^ 10) +> r) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 9)) TLone (W'' ++ [D1, D0]) D2 r) := by
  change (lstack (W'' ++ [D0, D1]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~
    [1, 1, 1] ⟪S.SA⟫>
    [0, 0, 0, 0, 0, 0, 0, 0] +> ([0, 0] +> r)) ==>* _
  follow (S.rs_open (lstack (W'' ++ [D0, D1]).reverse (base TLone l0)) ([0, 0] +> r))
  follow (S.low9 (lstack (W'' ++ [D0, D1]).reverse (base TLone l0)) r)
  change (lstack (W'' ++ [D0, D1]).reverse (base TLone l0) ⟪S.SA⟫>
    [0, 0, 0, 0] +> ([0, 0, 0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)) ==>* _
  follow (erases (W'' ++ [D0, D1]).reverse (base TLone l0) ([0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB TLone l0 (Ercat (W'' ++ [D0, D1]).reverse +> [0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  have hn : W'' ++ [D0, D1] ≠ [] := by cases W'' <;> simp
  have h3a : count3 (W'' ++ [D0, D1]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W'' ++ [D0, D1]) (l0 <~ [1, 1, 1]) ([0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) hn h3a)
  have hassoc1 : W'' ++ [D0, D1] = (W'' ++ [D0]) ++ [D1] := by simp [List.append_assoc]
  rw [hassoc1, decstack_app]
  follow (S.trig_1g (decstack (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ TB TLone)) ([0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back TLone (W'' ++ [D0]) (l0 <~ [1, 1, 1]) D2 ([0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +>
    r) ctl)
  rw [← Str_app_assoc (Ercat (W'' ++ [D0]).reverse) (Er' D2), ← Ercat_snoc]
  have h3b : count3 ((W'' ++ [D0]) ++ [D2]) = 0 := by rw [count3_app, count3_app, h3]; rfl
  follow (rcopy ((W'' ++ [D0]) ++ [D2]) (l0 <~ [1, 1, 1] <~ [1, 1, 1]) ([0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r)
    (app_cons_nn (W'' ++ [D0]) D2 []) h3b)
  rw [decstack_app]
  follow
    (S.e2_2 (decstack (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~
      TB TLone)) ([1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back' TLone (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1]) ([0, 0, 1, 1, 1, 1, 1, 1, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  have h3c : count3 (W'' ++ [D0]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~
    [1, 1, 1]) ([0, 0, 1, 1, 1, 1, 1, 1, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)
    (app_cons_nn W'' D0 []) h3c)
  rw [decstack_app]
  follow (S.e3_0 (decstack W'' (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone)) r)
  change (decstack W'' (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone) <~ [1] <~ Rl D1 <~
    Rl D0 <~ Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ (topok_tb _ ctl)]
  unfold RecT
  rw [List.reverse_append]
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, lstack]
  rfl

theorem s3_Eeven0 (R : ℕ) (l0 rest : side) (hR : 11 ≤ R) (hR2 : R ≤ 105) :
    S3run l0 (List.replicate (2 * R + 1) Dm ++ LrE 0 ++ [D2]) (2 * R + 3)
      ((zm R ++ [D0, D0, D2, D2, Dm, Dm]) ++ zm (R - 2) ++ [D0]) rest := by
  set Nn := 2 * R + 3
  have PN : (4096 : ℤ) ≤ (4 : ℤ) ^ (Nn - 1) := by
    have hmono := pow4_mono 6 (Nn - 1) (by omega)
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R + 1) Dm ++ LrE 0 ++ [D2] =
      List.replicate (2 * R + 1) Dm ++ (LrE 0 ++ [D2]) := by simp [List.append_assoc]
  rw [hassoc_in]
  apply s3_skel (2 * R + 1) (LrE 0 ++ [D2]) (LrE 0 ++ [D1]) Nn R R
    (zm R ++ [D0, D0, D2, D2, Dm, Dm]) l0 rest
    (by omega) (by rfl) (by decide) (by unfold LrE; simp; omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R) (LrE 0) (by omega) rfl)
    rfl rfl (by omega) (by unfold LrE; simp; omega)
    (by have : lv (gw ((LrE 0 ++ [D1]) ++ [D1]) 2) = 1285 := rfl; rw [this]; omega)
    (by have : lv ((LrE 0 ++ [D1]) ++ [D2]) = 322 := rfl; rw [this]; omega)
    (by omega) (by omega) (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : Nn - R + 1 = R + 4 := by omega
  have h2 : R + 4 - R = 4 := by omega
  rw [h1, h2]
  have CL : (SG (R + 4) 4).length =
      6 + 2 * (4 ^ (R + 4) - 1) + (6 + 2 * (4 ^ (R + 0 + 3) - 1) + (SG (R + 2) 2).length) := by
    rw [SG_len (R + 4) 3, show R + 4 - 1 = R + 0 + 3 by omega, SG_len (R + 0 + 3) 2]
    rw [show R + 0 + 3 - 1 = R + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [D0] D1 0 R 0 (R + 4) B d l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 3) - 1))) +> SG (R + 2) 2 +> tail)
    (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have EW : zm R ++ [D0] ++ List.replicate 0 Dm ++ [D0] ++ [D1] ++ List.replicate 0 Dm ++
    [D1, D1] ++ List.replicate (R - 1) D2 =
      zm R ++ [D0] ++ LrE 0 ++ [D1, D1] ++ List.replicate (R - 1) D2 := by
    unfold LrE; simp [List.replicate, List.append_assoc]
  rw [EW] at S1 C1
  obtain ⟨R2, S2, C2⟩ := ee_b 0 R (l0' <~ (([1] : zF) ^ R1)) (SG (R + 2) 2 +> tail) (by omega)
  have HQ : count3 (zm R ++ [D0, D0, D2]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R4, S4, C4⟩ := ttail (zm R ++ [D0, D0, D2]) D1 R
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) tail HQ (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R2 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 4) 4 +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 4) - 1))) +>
          ([1, 1, 1, 1, 1, 1] +>
            ((([0] : zF) ^ (2 * (4 ^ (R + 3) - 1))) +> (SG (R + 2) 2 +> tail)))) := by
      rw [SG_S (R + 4) 3, show R + 4 - 1 = R + 3 by omega, SG_S (R + 3) 2, show R + 3 - 1 = R + 2 by
        omega]
    rw [hSG_init]
    follow S1
    follow S2
    have hw4 : zm R ++ [D0, D0, D2] ++ List.replicate 0 Dm ++ [D1, D1] ++ List.replicate R D2 =
        (zm R ++ [D0, D0, D2]) ++ [D1] ++ [D1] ++ List.replicate R D2 := by
      simp [List.replicate, List.append_assoc]
    rw [hw4]
    follow S4
    dsimp only [sc]
    rw [ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]
    unfold LrE at C1 C2
    cz_all; omega

theorem s3_Oeven0 (R : ℕ) (l0 rest : side) (hR : 11 ≤ R) (hR2 : R ≤ 58) :
    S3run l0 (List.replicate (2 * R) Dm ++ LrO 0 ++ [D2]) (2 * R + 1)
      ((zm (R - 1) ++ [D0, D0, Dm, D2, Dm, Dm]) ++ zm (R - 3) ++ [D0]) rest := by
  set Nn := 2 * R + 1
  have PN : (4096 : ℤ) ≤ (4 : ℤ) ^ (Nn - 1) := by
    have hmono := pow4_mono 6 (Nn - 1) (by omega)
    have : (4 : ℤ) ^ 6 = 4096 := rfl
    omega
  have hassoc_in : List.replicate (2 * R) Dm ++ LrO 0 ++ [D2] =
      List.replicate (2 * R) Dm ++ (LrO 0 ++ [D2]) := by simp [List.append_assoc]
  have hsub3 : R - 3 = R - 1 - 2 := by omega
  rw [hassoc_in, hsub3]
  apply s3_skel (2 * R) (LrO 0 ++ [D2]) (LrO 0 ++ [D1]) Nn (R - 1) (R - 1)
    (zm (R - 1) ++ [D0, D0, Dm, D2, Dm, Dm]) l0 rest
    (by omega) (by rfl) (by decide) (by unfold LrO; simp; omega)
    (by rw [← List.append_assoc]; exact inv_restart (2 * R - 1) (LrO 0) (by omega) rfl)
    rfl rfl (by omega) (by unfold LrO; simp; omega)
    (by have : lv (gw ((LrO 0 ++ [D1]) ++ [D1]) 2) = 709 := rfl; rw [this]; omega)
    (by have : lv ((LrO 0 ++ [D1]) ++ [D2]) = 178 := rfl; rw [this]; omega)
    (by omega) (by omega) (by simp [count3_app, count3_zm, count3])
  intro B d l0' tail hI hd hl hv
  have h1 : Nn - (R - 1) + 1 = R + 3 := by omega
  have h2 : R + 3 - (R - 1) = 4 := by omega
  rw [h1, h2]
  have CL : (SG (R + 3) 4).length =
      6 + 2 * (4 ^ (R + 3) - 1) + (6 + 2 * (4 ^ (R + 0 + 2) - 1) + (SG (R - 1 + 2) 2).length) := by
    rw [SG_len (R + 3) 3, show R + 3 - 1 = R + 0 + 2 by omega, SG_len (R + 0 + 2) 2]
    rw [show R + 0 + 2 - 1 = R - 1 + 2 by omega]
  obtain ⟨R1, S1, C1⟩ := conv [] D2 0 (R - 1) 1 (R + 3) B d l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ (R + 0 + 2) - 1))) +> SG (R - 1 + 2) 2 +> tail)
    (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) hI hd (by simp [hl]; omega) (by omega) hv
  have EW : zm (R - 1) ++ [D0] ++ List.replicate 1 Dm ++ [] ++ [D2] ++ List.replicate 0 Dm ++
    [D1, D1] ++ List.replicate (R - 1 - 1) D2 =
      zm R ++ LrO 0 ++ [D1, D1] ++ List.replicate (R - 2) D2 := by
    rw [zm_pred R (by omega), show R - 1 - 1 = R - 2 by omega]
    unfold LrO; simp [List.replicate, List.append_assoc]
  rw [EW] at S1 C1
  obtain ⟨R2, S2, C2⟩ := oe_a 0 R (l0' <~ (([1] : zF) ^ R1)) (SG (R - 1 + 2) 2 +> tail) (by omega)
  have HQ : count3 (zm (R - 1) ++ [D0, D0, Dm]) = 0 := by rw [count3_app, count3_zm]; rfl
  obtain ⟨R4, S4, C4⟩ := ttail (zm (R - 1) ++ [D0, D0, Dm]) D1 (R - 1)
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) tail HQ (Or.inr (Or.inr rfl)) (by omega)
  refine ⟨R4 + R2 + R1, ?_, ?_⟩
  · have hSG_init : SG (R + 3) 4 +> tail =
        [1, 1, 1, 1, 1, 1] +> ((([0] : zF) ^ (2 * (4 ^ (R + 3) - 1))) +>
          ([1, 1, 1, 1, 1, 1] +>
            ((([0] : zF) ^ (2 * (4 ^ (R + 0 + 2) - 1))) +> (SG (R - 1 + 2) 2 +> tail)))) := by
      rw [SG_S (R + 3) 3, show R + 3 - 1 = R + 0 + 2 by
        omega, SG_S (R + 0 + 2) 2, show R + 0 + 2 - 1 = R - 1 + 2 by omega]
    rw [hSG_init]
    follow S1
    follow S2
    have hw4 : zm (R - 1) ++ [D0, D0] ++ List.replicate 1 Dm ++ [D1, D1] ++
      List.replicate (R - 1) D2 =
        (zm (R - 1) ++ [D0, D0, Dm]) ++ [D1] ++ [D1] ++ List.replicate (R - 1) D2 := by
      simp [List.replicate, List.append_assoc]
    rw [hw4]
    follow S4
    dsimp only [sc]
    rw [ones_sides, ones_sides]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · rw [CL]
    unfold LrO at C1 C2
    cz_all; omega

def p012b : dg → Bool
  | D0 | D1 | D2 => true
  | _ => false

omit S in
theorem pos012_dec (l : List dg) (h : l.all p012b = true) : ∀ x ∈ l, pos012 x := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  cases x <;>
    first | contradiction | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem s3_17 (l0 rest : side) :
    S3run l0 (List.replicate 14 Dm ++ [D1, D0]) 15 ((zm 7 ++ [D2, D0, Dm, Dm]) ++ zm 4 ++
      [D0]) rest := by
  change S3run l0 (List.replicate 14 Dm ++ [D1, D0]) 15 ((zm 7 ++ [D2, D0, Dm, Dm]) ++ zm (6 - 2) ++
    [D0]) rest
  apply s3_skel 14 [D1, D0] [D1, Dm] 15 6 6 (zm 7 ++ [D2, D0, Dm, Dm]) l0 rest
    (by decide) rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl
  intro B d l0' tail hI hd hl hv
  have hgw6 : lv (gw ([D1, Dm] ++ [D1]) 6) = 107521 := rfl
  rw [hgw6] at hv
  obtain ⟨B4, E4, hI4, hl4, hv4⟩ := pa_conv B d hI (by rw [hv, hl]; decide)
  rw [hv] at hv4
  have hB4 : B4.length = 9 := by omega
  have FC5 : ∀ w ∈ [D1] ++ List.replicate 5 D2, pos012 w := pos012_dec _ rfl
  obtain ⟨R1, S1, C1⟩ := xpat_auto (zm 6) Dm B4 D0 1 [] D1 1 ([D1] ++ List.replicate 5 D2) D3 l0'
    ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ 9 - 1))) +> SG 8 2 +> tail)
    (count3_zm 6) (Or.inl rfl) hI4 (by decide) (by omega) (by intro _ h; contradiction) (Or.inl rfl)
    FC5 (by decide) (by decide) (by decide) (by rw [hB4]; rfl) (by rw [hv4]; rfl)
    (by rw [hv4, hB4]; decide) (by rw [hB4]; decide) (by decide)
  set B5 := [Dm, D1] ++ List.replicate 5 D2 ++ [D3]
  have FC6 : ∀ w ∈ [D1] ++ List.replicate 6 D2, pos012 w := pos012_dec _ rfl
  have hlvB5 : lv (B5 ++ [D0]) = 147460 := by decide
  have hlvC6 : lv (([D1] ++ List.replicate 6 D2) ++ [D3]) = 147457 := by decide
  have hlenB5 : B5.length = 8 := rfl
  obtain ⟨R2, S2, C2⟩ := xstep_auto (zm 7) D1 B5 D0 ([D1] ++ List.replicate 6 D2) D3
    (l0' <~ (([1] : zF) ^ R1)) (SG 8 2 +> tail) (count3_zm 7) (Or.inr (Or.inr rfl))
    (by unfold B5; decide) (by decide) (by rw [hlenB5]; decide) FC6 (by decide)
    (by rw [hlenB5]; decide) (by omega) (by rw [hlvB5, hlenB5]; decide)
      (by rw [hlvC6, hlenB5]; decide)
  have HQ : count3 (zm 7 ++ [D2]) = 0 := rfl
  obtain ⟨R3, S3, C3⟩ := ttail (zm 7 ++ [D2]) Dm 6
    (l0' <~ (([1] : zF) ^ R1) <~ (([1] : zF) ^ R2)) tail HQ (Or.inl rfl) (by decide)
  refine ⟨R3 + R2 + R1, ?_, ?_⟩
  · have hSG10 : SG (15 - 6 + 1) (15 - 6 + 1 - 6) = SG 10 4 := rfl
    rw [hSG10, SG_S 10 3, show 10 - 1 = 9 by rfl, SG_S 9 2, show 9 - 1 = 8 by rfl]
    follow (recT_absorb l0' TLone (zm 6 ++ B) d
      ((([0] : zF) ^ (2 * (4 ^ 10 - 1))) +>
        ([1, 1, 1, 1, 1, 1] +> (([0] : zF) ^ (2 * (4 ^ 9 - 1))) +> SG 8 2 +> tail)))
    have hassoc1 : (zm 6 ++ B) ++ [d] = zm 6 ++ [Dm] ++ B4 := by
      rw [List.append_assoc, E4]; simp [List.append_assoc]
    have h10 : 10 = B4.length + 1 := by omega
    rw [hassoc1, h10]
    follow S1
    dsimp only [sc]
    follow (recT_absorb (l0' <~ (([1] : zF) ^ R1)) TLone
      (zm 6 ++ [D0] ++ List.replicate 1 Dm ++ [] ++ [D1] ++ List.replicate 1 Dm ++
        ([D1] ++ List.replicate 5 D2)) D3
      ((([0] : zF) ^ (2 * (4 ^ 9 - 1))) +> SG 8 2 +> tail))
    have hassoc2 : (zm 6 ++ [D0] ++ List.replicate 1 Dm ++ [] ++ [D1] ++ List.replicate 1 Dm ++
      ([D1] ++ List.replicate 5 D2)) ++ [D3] =
        zm 7 ++ [D1] ++ B5 := by
      unfold B5; rfl
    rw [hassoc2]
    follow S2
    dsimp only [sc]
    have hsub5 : B5.length - ([D1] ++ List.replicate 6 D2).length = 1 := rfl
    rw [hsub5]
    have hassoc3 : zm 7 ++ [D2] ++ List.replicate 1 Dm ++ ([D1] ++ List.replicate 6 D2) =
        (zm 7 ++ [D2]) ++ [Dm] ++ [D1] ++ List.replicate 6 D2 := rfl
    rw [hassoc3]
    follow S3
    dsimp only [sc]
    rw [ones_sides, ones_sides]
    rfl
  · have EC4 : cls (B ++ [d]) = cls (Dm :: B4) := by rw [E4]
    -- Keep every `SG` length syntactically aligned so the kernel never evaluates one.
    have L1 : (SG (15 - 6 + 1) (15 - 6 + 1 - 6)).length =
        6 + 2 * (4 ^ (15 - 6 + 1) - 1) + (SG (15 - 6 + 1 - 1) 3).length := SG_len (15 - 6 + 1) 3
    have L2 : (SG (15 - 6 + 1 - 1) 3).length =
        6 + 2 * (4 ^ (15 - 6 + 1 - 1) - 1) + (SG (15 - 6 + 1 - 1 - 1) 2).length :=
          SG_len (15 - 6 + 1 - 1) 2
    rw [show SG (6 + 2) 2 = SG (15 - 6 + 1 - 1 - 1) 2 from rfl] at C3
    clear S1 S2 S3
    generalize (SG (15 - 6 + 1) (15 - 6 + 1 - 6)).length = sA at L1 ⊢
    generalize (SG (15 - 6 + 1 - 1) 3).length = sB at L1 L2
    generalize (SG (15 - 6 + 1 - 1 - 1) 2).length = sC at L2 C3
    norm_num at L1 L2
    rw [hB4] at C1
    unfold B5 at C2
    simp only [List.length_cons, List.length_append, List.length_replicate,
      List.length_nil] at C1 C2 C3
    cz_all; omega

theorem glue_17 (K : ℕ → ℕ → List ℕ)
    (K1 : ∀ x : ℕ, K 1 x = [x + 12])
    (KS_eq : ∀ N x : ℕ, 1 ≤ N →
      K (N + 1) x = K N (2 * 4 ^ (N + 1) - 3 * (N + 1) - 8) ++ [x + 3 * (N + 1) + 9])
    (l0 : side) (x : ℕ) (T : side)
    (hx : x + 3 * 15 + 3 = 2 * (4 ^ 16 - 4)) :
    Glued K l0 (List.replicate 14 D2 ++ [Dm] ++ List.replicate 0 D2) 15 x
      ((zm 7 ++ [D2, D0, Dm, Dm]) ++ zm 4 ++ [D0]) T := by
  obtain ⟨Rt, S3, C3⟩ := s3_17 (l0 <~ (([1] : zF) ^ 9)) T
  have LS := S3B_len K K1 KS_eq 15 x (by omega)
  refine ⟨Rt + 9, ?_, ?_⟩
  · rw [zeros6_eq, S3B_SG K K1 KS_eq 15 x _ (by omega)]
    have hsplit : x + 3 * 15 + 9 = 6 + (x + 3 * 15 + 3) := by omega
    have hlr : toks (List.replicate 14 Dm ++ [D0, D1]) =
        2 :: (toks (List.replicate 14 D2 ++ [Dm] ++ List.replicate 0 D2) ++ [3]) := by
      simpa using lr_even 14 0
    rw [hsplit, zeros_split, hx, lone_reading (List.replicate 14 D2 ++ [Dm] ++ List.replicate 0 D2)
      (List.replicate 14 Dm ++ [D0, D1]) l0 hlr, glue_cfg_eq]
    follow (restart17 (List.replicate 14 Dm) l0 _ (count3_repeatm 14))
    follow S3
    rw [ones_sides]
  · cz_all; omega

def REM17 : zF := Ercat ([D0, D0] ++ List.replicate 13 Dm) ++ Zl D3
def D17 : List dg := List.replicate 13 Dm ++ [D0, D1]
def WX17 : List dg := List.replicate 14 D2 ++ [Dm] ++ List.replicate 0 D2
def W117 : List dg := (zm 7 ++ [D2, D0, Dm, Dm]) ++ zm 4 ++ [D0]

theorem step17 (W : List dg) (d : dg) (N R : ℕ) (HL : LevD 17 47 W d N R) :
    Next 35 95 W d N R := by
  obtain ⟨k2, Hk2⟩ := count_to_top D17 D0 (by decide)
  apply level_step 17 47 11 27 50 0 k2 REM17 D17 WX17 W117 D0
    (by decide) (by decide) (by decide) (by decide)
  · intro l n r
    have h27 : (([0] : zF) ^ (2 * 27)) +> r = (([0] : zF) ^ (2 * 26)) +> [0, 0] +> r := rfl
    rw [h27]
    unfold REM17
    rw [Str_app_assoc]
    exact fire17 l n r
  · intro l0 r
    unfold REM17
    rw [Str_app_assoc, pow_zero_list, listblank_append_nil]
    have hD17 : D17 = (D0 :: List.replicate 13 Dm).reverse ++ [sc D0] := rfl
    rw [hD17]
    exact s1_z3 l0 (TDig D2) WX17 D2 D0 (D0 :: List.replicate 13 Dm) r (Or.inl rfl) rfl
  · decide
  · intro W0 d0 k l0 r HI Hd Hs Hl Hv
    unfold WX17 at Hv ⊢
    exact HC_E 14 0 W0 d0 k l0 r HI Hd Hs Hl Hv (by rw [Hl]; decide)
  · decide
  · decide
  · decide
  · exact Hk2
  · decide
  · decide
  · intro l0 x T Hx
    exact glue_17 KS KS1 KSs l0 x T Hx
  · decide
  · exact ⟨_, rfl⟩
  · decide
  · exact HL

def REM35 : zF := Ercat ([Dm, D2] ++ List.replicate 31 Dm) ++ Zl D3
def D35 : List dg := List.replicate 31 Dm ++ [D2, D0]
def WX35 : List dg := List.replicate 31 D2 ++ [D1, D0] ++ List.replicate 0 D2
def W135 : List dg := (zm 15 ++ [D0, D0, Dm, D2, Dm, Dm]) ++ zm 13 ++ [D0]

theorem step35 (W : List dg) (d : dg) (N R : ℕ) (HL : LevD 35 95 W d N R) :
    Next 71 191 W d N R := by
  obtain ⟨k2, Hk2⟩ := count_to_top D35 D0 (by decide)
  apply level_step 35 95 23 55 104 3 k2 REM35 D35 WX35 W135 D0
    (by decide) (by decide) (by decide) (by decide)
  · intro l n r
    have h55 : (([0] : zF) ^ (2 * 55)) +> r = (([0] : zF) ^ (2 * 54)) +> [0, 0] +> r := rfl
    rw [h55]
    unfold REM35
    rw [Str_app_assoc]
    exact fire35 l n r
  · intro l0 r
    unfold REM35
    rw [Str_app_assoc, ← ones3_eq]
    have hD35 : D35 = (D2 :: List.replicate 31 Dm).reverse ++ [D0] := rfl
    rw [hD35]
    exact s1_z3t l0 (TDig D2) WX35 D2 Dm D0 (D2 :: List.replicate 31 Dm) r (Or.inl ⟨rfl, rfl⟩) rfl
  · decide
  · intro W0 d0 k l0 r HI Hd _ Hl Hv
    exact HC_O WX35 W0 d0 k l0 r HI Hd (pos012_dec _ rfl) (by rw [Hl]; rfl) Hv (by rw [Hl]; decide)
  · decide
  · decide
  · decide
  · exact Hk2
  · decide
  · decide
  · intro l0 x T Hx
    apply glue KS KS1 KSs WX35 (List.replicate 32 Dm ++ LrO 0) 33 x W135 l0 T rfl rfl (by omega) Hx
    have Hs := s3_Oeven0 16 (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by omega)
    unfold W135
    simpa [List.append_assoc] using Hs
  · decide
  · exact ⟨_, rfl⟩
  · decide
  · exact HL

def REM71 : zF := Ercat ([D1, D1, D0] ++ List.replicate 66 Dm) ++ Zl D1
def D71 : List dg := List.replicate 66 Dm ++ [D0, D1, D1]
def WX71 : List dg := List.replicate 67 D2 ++ [Dm] ++ List.replicate 1 D2
def W171 : List dg := (zm 33 ++ [D0, D0, D2, D2, Dm, Dm]) ++ zm 31 ++ [D0]

set_option maxRecDepth 200000 in
theorem step71 (W : List dg) (d : dg) (N R : ℕ) (HL : LevD 71 191 W d N R) :
    Next 143 383 W d N R := by
  obtain ⟨k2, Hk2⟩ := count_to_top D71 D2 (by decide)
  apply level_step 71 191 47 109 212 0 k2 REM71 D71 WX71 W171 D2
    (by decide) (by decide) (by decide) (by decide)
  · intro l n r
    have h109 : (([0] : zF) ^ (2 * 109)) +> r = (([0] : zF) ^ (2 * 108)) +> [0, 0] +> r := rfl
    rw [h109]
    unfold REM71
    rw [Str_app_assoc]
    exact fire71 l n r
  · intro l0 r
    unfold REM71
    rw [Str_app_assoc, pow_zero_list, listblank_append_nil]
    have hD71 : [D1, D1, D0] ++ List.replicate 66 Dm = D71.reverse := rfl
    rw [hD71]
    exact s1_low1 l0 (TDig D2) WX71 D2 D71 r (by decide) rfl
  · decide
  · intro W0 d0 k l0 r HI Hd Hs Hl Hv
    unfold WX71 at Hv ⊢
    exact HC_E 67 1 W0 d0 k l0 r HI Hd Hs Hl Hv (by rw [Hl]; decide)
  · decide
  · decide
  · decide
  · exact Hk2
  · decide
  · decide
  · intro l0 x T Hx
    apply glue KS KS1 KSs WX71 (List.replicate 67 Dm ++ LrE 0) 69 x W171 l0 T rfl rfl (by omega) Hx
    have Hs := s3_Eeven0 33 (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by omega)
    unfold W171
    simpa [List.append_assoc] using Hs
  · decide
  · exact ⟨_, rfl⟩
  · decide
  · exact HL

def REM143 : zF := Ercat ([D0, D2] ++ List.replicate 138 Dm) ++ Er' D0 ++ [1, 1, 1, 1, 1, 1, 1]
def D143 : List dg := List.replicate 138 Dm ++ [D2, D0, D0]
def WX143 : List dg := List.replicate 138 D2 ++ [D1, D0] ++ List.replicate 1 D2
def W1143 : List dg :=
    (zm 69 ++ [D0, D2] ++ zm 0 ++ [D0] ++ [D2, Dm, Dm]) ++ zm (69 + 0 - 2) ++ [D0]

set_option maxRecDepth 200000 in
theorem step143 (W : List dg) (d : dg) (N R : ℕ) (HL : LevD 143 383 W d N R) :
    Next 287 767 W d N R := by
  obtain ⟨k2, Hk2⟩ := count_to_top D143 D0 (by decide)
  apply level_step 143 383 95 215 428 0 k2 REM143 D143 WX143 W1143 D0
    (by decide) (by decide) (by decide) (by decide)
  · intro l n r
    have h215 : (([0] : zF) ^ (2 * 215)) +> r = (([0] : zF) ^ (2 * 214)) +> [0, 0] +> r := rfl
    rw [h215]
    unfold REM143
    rw [List.append_assoc, Str_app_assoc, Str_app_assoc]
    exact fire143 l n r
  · intro l0 r
    unfold REM143
    rw [Str_app_assoc, pow_zero_list, listblank_append_nil]
    have hD143 : Ercat ([D0, D2] ++ List.replicate 138 Dm) ++ Er' D0 = Ercat D143.reverse := rfl
    rw [hD143]
    exact s1_m1 l0 (TDig D2) WX143 D2 D143 r (by decide) rfl
  · decide
  · intro W0 d0 k l0 r HI Hd _ Hl Hv
    exact HC_O WX143 W0 d0 k l0 r HI Hd (pos012_dec _ rfl) (by rw [Hl]; rfl) Hv (by rw [Hl]; decide)
  · decide
  · decide
  · decide
  · exact Hk2
  · decide
  · decide
  · intro l0 x T Hx
    apply glue KS KS1 KSs WX143 (List.replicate 139 Dm ++
      LrO 1) 141 x W1143 l0 T rfl rfl (by omega) Hx
    have Hs := s3_Oodd 0 69 (l0 <~ (([1] : zF) ^ 9)) T (by omega) (by decide)
    unfold W1143
    simpa [List.append_assoc] using Hs
  · decide
  · exact ⟨_, rfl⟩
  · decide
  · exact HL

def withReducedNat {α : Sort _} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

omit S in
theorem withReducedNat_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : withReducedNat n k = k n := by
  cases n <;> rfl

def rpf1 : ℕ → top → List dg → List dg → Option (ℕ × top × List dg)
  | 0, _, _, _ => none
  | _ + 1, tp, rout, [] => some (0, tp, rout)
  | n + 1, tp, rout, D3 :: ds' =>
      match rout with
      | [] =>
          match tp with
          | TDig D2 => rpf1 n (TDig D3) [Dm] ds'
          | _ => none
      | dh :: rout0 =>
          match dh with
          | D0 | D2 => rpf1 n tp (Dm :: sc dh :: rout0) ds'
          | Dm | D1 =>
              if topokb tp then
                match rpf1 n tp [] (sc dh :: rout0).reverse with
                | some (k1, tp1, rout2) =>
                    match rpf1 n tp1 rout2 (Dm :: ds') with
                    | some (k2, tp', r') =>
                        withReducedNat (k2 + (k1 + 3)) (fun k => some (k, tp', r'))
                    | none => none
                | none => none
              else none
          | D3 => none
  | n + 1, tp, rout, d :: ds' => rpf1 n tp (d :: rout) ds'

omit S in
theorem rpf1_to_rpf (n : ℕ) (tp : top) (rout ds : List dg) (k : ℕ) (tp' : top) (rout' : List dg)
    (h : rpf1 n tp rout ds = some (k, tp', rout')) :
    rpf n tp rout ds = some ((([1] : zF) ^ k), tp', rout') := by
  induction n generalizing tp rout ds k tp' rout' with
  | zero => contradiction
  | succ n ih =>
    rcases ds with _ | ⟨d, ds'⟩
    · simp only [rpf1, rpf, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rcases d with _ | _ | _ | _ | _
      · exact ih tp (Dm :: rout) ds' k tp' rout' h
      · exact ih tp (D0 :: rout) ds' k tp' rout' h
      · exact ih tp (D1 :: rout) ds' k tp' rout' h
      · exact ih tp (D2 :: rout) ds' k tp' rout' h
      · rcases rout with _ | ⟨dh, rout0⟩
        · rcases tp with ⟨_ | _ | _ | _ | _⟩ | _ <;> try contradiction
          exact ih (TDig D3) [Dm] ds' k tp' rout' h
        · rcases dh with _ | _ | _ | _ | _
          · simp only [rpf1, rpf, sc, List.reverse_cons] at h ⊢
            rcases h_tp : topokb tp with _ | _
            · simp [h_tp] at h
            · simp only [h_tp, ↓reduceIte] at h ⊢
              rcases h_e1 : rpf1 n tp [] (rout0.reverse ++ [D0]) with _ | ⟨k1, tp1, rout2⟩
              · simp [h_e1] at h
              · simp only [h_e1, ih tp [] (rout0.reverse ++ [D0]) k1 tp1 rout2 h_e1] at h ⊢
                rcases h_e2 : rpf1 n tp1 rout2 (Dm :: ds') with _ | ⟨k2, tp2, r2⟩
                · simp [h_e2] at h
                · simp only [h_e2, withReducedNat_eq, ih tp1 rout2 (Dm :: ds') k2 tp2 r2 h_e2,
                    Option.some.injEq, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, rfl⟩
                  rw [lpow_add, lpow_add, ← List.append_assoc]; rfl
          · exact ih tp (Dm :: sc D0 :: rout0) ds' k tp' rout' h
          · simp only [rpf1, rpf, sc, List.reverse_cons] at h ⊢
            rcases h_tp : topokb tp with _ | _
            · simp [h_tp] at h
            · simp only [h_tp, ↓reduceIte] at h ⊢
              rcases h_e1 : rpf1 n tp [] (rout0.reverse ++ [D2]) with _ | ⟨k1, tp1, rout2⟩
              · simp [h_e1] at h
              · simp only [h_e1, ih tp [] (rout0.reverse ++ [D2]) k1 tp1 rout2 h_e1] at h ⊢
                rcases h_e2 : rpf1 n tp1 rout2 (Dm :: ds') with _ | ⟨k2, tp2, r2⟩
                · simp [h_e2] at h
                · simp only [h_e2, withReducedNat_eq, ih tp1 rout2 (Dm :: ds') k2 tp2 r2 h_e2,
                    Option.some.injEq, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, rfl⟩
                  rw [lpow_add, lpow_add, ← List.append_assoc]; rfl
          · exact ih tp (Dm :: sc D2 :: rout0) ds' k tp' rout' h
          · contradiction

def incf1 (n : ℕ) (tp : top) (ws : List dg) (d0 : dg) : Option (ℕ × top × List dg × dg) :=
  match d0 with
  | D0 | D2 => some (0, tp, ws, sc d0)
  | D1 =>
      if topokb tp then
        match ws with
        | [] => some (3, tp, [], D2)
        | _ =>
            match rpf1 n tp [] ws with
            | some (k, tp', rout) =>
                if tbokb tp' then
                  withReducedNat (k + 3) (fun k' => some (k', tp', rout.reverse, D2))
                else none
            | none => none
      else none
  | D3 =>
      if topokb tp then
        match ws with
        | [] => none
        | _ =>
            match rpf1 n tp [] ws with
            | some (k, tp1, d1 :: rout) =>
                match d1 with
                | D0 | D2 =>
                    if tbokb tp1 then
                      withReducedNat (k + 3) (fun k' => some (k', tp1, rout.reverse ++ [sc d1], D0))
                    else none
                | Dm | D1 =>
                    if topokb tp1 then
                      match rpf1 n tp1 [] (sc d1 :: rout).reverse with
                      | some (k2, tp', rout2) =>
                          if tbokb tp' then
                            withReducedNat (k2 + 3 + (k + 3))
                              (fun k' => some (k', tp', rout2.reverse, D0))
                          else none
                      | none => none
                    else none
                | D3 => none
            | _ => none
      else none
  | Dm => none

omit S in
theorem incf1_to_incf (n : ℕ) (tp : top) (ws : List dg) (d0 : dg) (k : ℕ) (tp' : top) (ws' : List
dg) (d0' : dg)
    (h : incf1 n tp ws d0 = some (k, tp', ws', d0')) :
    incf n tp ws d0 = some ((([1] : zF) ^ k), tp', ws', d0') := by
  cases d0 with
  | Dm => contradiction
  | D0 =>
    simp only [incf1, incf, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  | D2 =>
    simp only [incf1, incf, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  | D1 =>
    dsimp only [incf1, incf] at h ⊢
    cases h_tp : topokb tp with
    | false => simp [h_tp] at h
    | true =>
      simp only [h_tp, ↓reduceIte] at h ⊢
      cases ws with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      | cons t ts =>
        dsimp only at h ⊢
        rcases h_rpf : rpf1 n tp [] (t :: ts) with _ | ⟨k1, tp1, rout⟩
        · simp [h_rpf] at h
        · rw [h_rpf] at h
          rw [rpf1_to_rpf n tp [] (t :: ts) k1 tp1 rout h_rpf]
          dsimp only at h ⊢
          cases h_tb : tbokb tp1 with
          | false => simp [h_tb] at h
          | true =>
            simp only [h_tb, ↓reduceIte, withReducedNat_eq, Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by rw [lpow_add]; rfl, rfl, rfl, rfl⟩
  | D3 =>
    dsimp only [incf1, incf] at h ⊢
    cases h_tp : topokb tp with
    | false => simp [h_tp] at h
    | true =>
      simp only [h_tp, ↓reduceIte] at h ⊢
      cases ws with
      | nil => contradiction
      | cons t ts =>
        dsimp only at h ⊢
        rcases h_rpf : rpf1 n tp [] (t :: ts) with _ | ⟨k1, tp1, _ | ⟨d1, rout⟩⟩
        · simp [h_rpf] at h
        · simp [h_rpf] at h
        · rw [h_rpf] at h
          rw [rpf1_to_rpf n tp [] (t :: ts) k1 tp1 (d1 :: rout) h_rpf]
          dsimp only at h ⊢
          cases d1 with
          | D0 | D2 =>
            cases h_tb : tbokb tp1 with
            | false => simp [h_tb] at h
            | true =>
              simp only [h_tb, ↓reduceIte, withReducedNat_eq, Option.some.injEq,
                Prod.mk.injEq] at h ⊢
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by rw [lpow_add]; rfl, rfl, rfl, rfl⟩
          | Dm | D1 =>
            cases h_tp1 : topokb tp1 with
            | false => simp [h_tp1] at h
            | true =>
              simp only [h_tp1, ↓reduceIte] at h ⊢
              rcases h_rpf2 : rpf1 n tp1 [] (sc _ :: rout).reverse with _ | ⟨k2, tp2, rout2⟩
              · rw [h_rpf2] at h; contradiction
              · rw [h_rpf2] at h
                rw [rpf1_to_rpf n tp1 [] _ k2 tp2 rout2 h_rpf2]
                dsimp only at h ⊢
                cases h_tb : tbokb tp2 with
                | false => simp [h_tb] at h
                | true =>
                  simp only [h_tb, ↓reduceIte, withReducedNat_eq, Option.some.injEq,
                    Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨?_, rfl, rfl, rfl⟩
                  rw [lpow_add, lpow_add, lpow_add]
                  simp only [List.append_assoc]; rfl
          | D3 => contradiction

def incs1 (n : ℕ) : ℕ → ℕ → top → List dg → dg → Option (ℕ × top × List dg × dg)
  | 0, acc, tp, ws, d0 => some (acc, tp, ws, d0)
  | k + 1, acc, tp, ws, d0 =>
      match incf1 n tp ws d0 with
      | some (k1, tp1, ws1, d1) =>
          withReducedNat (acc + k1) (fun acc' => incs1 n k acc' tp1 ws1 d1)
      | none => none

theorem incs1_sound (n k : ℕ) :
    ∀ (acc : ℕ) (tp : top) (ws : List dg) (d0 : dg) (acc' : ℕ) (tp' : top) (ws' : List dg)
      (d0' : dg) (l0 r : side),
      incs1 n k acc tp ws d0 = some (acc', tp', ws', d0') →
      (RecT (l0 <~ (([1] : zF) ^ acc)) tp ws d0 ((([0] : zF) ^ (2 * k)) +> r)) ==>*
        (RecT (l0 <~ (([1] : zF) ^ acc')) tp' ws' d0' r) := by
  induction k with
  | zero =>
    intro acc tp ws d0 acc' tp' ws' d0' l0 r h
    simp only [incs1, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ k ih =>
    intro acc tp ws d0 acc' tp' ws' d0' l0 r h
    dsimp only [incs1] at h
    rcases h1 : incf1 n tp ws d0 with _ | ⟨k1, tp1, ws1, d1⟩
    · simp [h1] at h
    · simp only [h1, withReducedNat_eq] at h
      rw [lpow0_2]
      follow (incf_sound n tp ws d0 (([1] : zF) ^ k1) tp1 ws1 d1 (l0 <~ (([1] : zF) ^ acc))
        ((([0] : zF) ^ (2 * k)) +> r) (incf1_to_incf n tp ws d0 k1 tp1 ws1 d1 h1))
      rw [ones_join]
      exact ih (acc + k1) tp1 ws1 d1 acc' tp' ws' d0' l0 r h


theorem top1_ovf (l0 r : side) :
    (RecT l0 (TDig D1) [D3, Dm, Dm, Dm, Dm, D1] D1 ([0, 0] +> r)) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 6)) (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] D2 r) := by
  unfold RecT
  dsimp only [lstack, Rl]
  follow (S.low1 (lstack ([D3, Dm, Dm, Dm, Dm, D1]).reverse (base (TDig D1) l0)) r)
  follow (erases ([D3, Dm, Dm, Dm, Dm, D1]).reverse (base (TDig D1) l0) ([0, 1, 1, 1, 1, 1, 1, 1] +>
    r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB (TDig D1) l0 (Ercat ([D3, Dm, Dm, Dm, Dm, D1]).reverse +>
    [0, 1, 1, 1, 1, 1, 1, 1] +> r) (Or.inl rfl))
  rw [dec_input, Bt_Bs]
  dsimp only [Bt, TB]
  simp only [Str_app_assoc]
  change (([1, 1, 0, 1, 1, 1, 0] +> ([0] +> (l0 <~ [1, 1, 1]))) ⟪C⟫>
    (bt D3 +> ([1] +> Bt [Dm, Dm, Dm, Dm, D1] +> [1, 1] +> [0, 1, 1, 1, 1, 1, 1, 1] +> r))) ==>* _
  follow (S.fire3_1 ([0] +> (l0 <~ [1, 1, 1])) ([1] +> Bt [Dm, Dm, Dm, Dm, D1] +> [1, 1] +>
    [0, 1, 1, 1, 1, 1, 1, 1] +> r))
  rw [Er_split]
  follow (S.turn2 (l0 <~ [1, 1, 1]) ([1, 1, 1, 0] +> [1] +> Bt [Dm, Dm, Dm, Dm, D1] +> [1, 1] +>
    [0, 1, 1, 1, 1, 1, 1, 1] +> r))
  change (decstack ([] : List dg).reverse ((l0 <~ [1, 1, 1] <~ [1, 1, 1]) <~ TB (TDig D2)) ⟪C⟫>
    Bt [Dm, Dm, Dm, Dm, Dm, D1] +> ([1, 1] +> [0, 1, 1, 1, 1, 1, 1, 1] +> r)) ==>* _
  follow (rpass (l0 <~ [1, 1, 1] <~ [1, 1, 1]) ([1, 1] +> [0, 1, 1, 1, 1, 1, 1, 1] +> r)
    (rp_copy (TDig D2) [Dm, Dm, Dm, Dm, Dm, D1] (by decide) []))
  rw [List.append_nil, List.reverse_reverse]
  follow
    (S.lowexit1 (decstack [Dm, Dm, Dm, Dm, Dm, D1] ((l0 <~ [1, 1, 1] <~ [1, 1, 1]) <~ [] <~
      TB (TDig D2))) r)
  change (decstack [Dm, Dm, Dm, Dm, Dm, D1] ((l0 <~ [1, 1, 1] <~ [1, 1, 1]) <~ TB (TDig D2)) <~
    [1] <~ Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base (TDig D2) _ (Or.inr (Or.inl rfl))]
  rfl

set_option maxRecDepth 200000 in
theorem s1_8 (l0 r : side) :
    (RecT l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0
      ([0] +> [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1] +> Ercat [Dm, Dm, Dm, Dm, Dm, D1].reverse +>
        Zl D3 +> r)) ==>*
      (RecT (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~
        (([1] : zF) ^ 3)) TLone [Dm, Dm, Dm, Dm, Dm, D2] D0 r) := by
  follow (s1_open l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 [Dm, Dm, Dm, Dm, Dm, D1] (Zl D3 +>
    r) (by decide))
  follow (rpass (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0) ([1, 1] +> Zl D3 +> r)
    (rp_copy TLone [Dm, Dm, Dm, Dm, Dm, D1] (by decide) []))
  rw [List.append_nil, List.reverse_reverse]
  dsimp only [Zl]
  have hassoc : [Dm, Dm, Dm, Dm, Dm, D1] = [Dm, Dm, Dm, Dm, Dm] ++ [D1] := rfl
  rw [hassoc, decstack_app]
  follow
    (S.trig_1g (decstack [Dm, Dm, Dm, Dm, Dm] (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~
      [] <~ TB TLone))
    ([1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back TLone [Dm, Dm, Dm, Dm, Dm] (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0) D2
    ([1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  rw [← Str_app_assoc (Ercat [Dm, Dm, Dm, Dm, Dm].reverse) (Er' D2), ← Ercat_snoc]
  follow (rcopy ([Dm, Dm, Dm, Dm, Dm] ++ [D2]) (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~
    [1, 1, 1])
    ([1, 1, 1, 1, 1, 1, 1] +> r) (by decide) (by decide))
  follow (S.exitT (decstack ([Dm, Dm, Dm, Dm, Dm] ++ [D2])
    (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~ [1, 1, 1] <~ TB TLone)) r)
  change (decstack [Dm, Dm, Dm, Dm, Dm, D2]
    (S2L l0 (TDig D2) [D2, D2, D2, D2, D2, D1] D0 <~ [1, 1, 1] <~ TB TLone) <~ [1] <~ Rl D0 <~
      [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ tblone]
  rfl

theorem restart8 (W'' : List dg) (l0 r : side) (h3 : count3 W'' = 0) :
    (lstack (W'' ++ [Dm, D2]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~
      [1, 1, 1] ⟪S.SA⟫> (([0] : zF) ^ 10) +> r) ==>*
      (RecT (l0 <~ (([1] : zF) ^ 9)) TLone (W'' ++ [D0, D1]) D2 r) := by
  change (lstack (W'' ++ [Dm, D2]).reverse (base TLone l0) <~ [1, 1, 0] <~ [0, 0] <~
    [1, 1, 1] ⟪S.SA⟫>
    [0, 0, 0, 0, 0, 0, 0, 0] +> ([0, 0] +> r)) ==>* _
  follow (S.rs_open (lstack (W'' ++ [Dm, D2]).reverse (base TLone l0)) ([0, 0] +> r))
  follow (S.low9 (lstack (W'' ++ [Dm, D2]).reverse (base TLone l0)) r)
  change (lstack (W'' ++ [Dm, D2]).reverse (base TLone l0) ⟪S.SA⟫>
    [0, 0, 0, 0] +> ([0, 0, 0, 0, 0, 0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)) ==>* _
  follow (erases (W'' ++ [Dm, D2]).reverse (base TLone l0) ([0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  rw [Ers_cat]
  simp only [Str_app_assoc]
  follow (turnB TLone l0 (Ercat (W'' ++ [Dm, D2]).reverse +> [0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  have hn : W'' ++ [Dm, D2] ≠ [] := by cases W'' <;> simp
  have h3a : count3 (W'' ++ [Dm, D2]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W'' ++ [Dm, D2]) (l0 <~ [1, 1, 1]) ([0, 0, 0, 0, 0, 0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) hn h3a)
  have hassoc1 : W'' ++ [Dm, D2] = (W'' ++ [Dm]) ++ [D2] := by simp [List.append_assoc]
  rw [hassoc1, decstack_app]
  follow (S.e2_2 (decstack (W'' ++ [Dm]) (l0 <~ [1, 1, 1] <~ TB TLone)) ([0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back' TLone (W'' ++ [Dm]) (l0 <~ [1, 1, 1]) ([0, 0, 1, 1, 1, 1, 1, 1, 0] +> [0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  have h3c : count3 (W'' ++ [Dm]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W'' ++ [Dm]) (l0 <~ [1, 1, 1] <~ [1, 1, 1]) ([0, 0, 1, 1, 1, 1, 1, 1, 0] +>
    [0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)
    (app_cons_nn W'' Dm []) h3c)
  rw [decstack_app]
  follow
    (S.trig_mg (decstack W'' (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone)) ([1, 1, 1, 1, 1, 1, 0] +>
      [0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r))
  follow (back TLone W'' (l0 <~ [1, 1, 1] <~ [1, 1, 1]) D0 ([1, 1, 1, 1, 1, 1, 0] +> [0, 0] +>
    [1, 1, 1, 1, 1, 1, 1] +> r) ctl)
  rw [← Str_app_assoc (Ercat W''.reverse) (Er' D0), ← Ercat_snoc]
  have h3d : count3 (W'' ++ [D0]) = 0 := by rw [count3_app, h3]; rfl
  follow (rcopy (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1]) ([1, 1, 1, 1, 1, 1, 0] +>
    [0, 0] +> [1, 1, 1, 1, 1, 1, 1] +> r)
    (app_cons_nn W'' D0 []) h3d)
  follow
    (S.e3_m2 (decstack (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone)) r)
  change (decstack (W'' ++ [D0]) (l0 <~ [1, 1, 1] <~ [1, 1, 1] <~ [1, 1, 1] <~ TB TLone) <~ [1] <~
    Rl D1 <~ Rl D2 <~ [1, 0] ⟪C⟫> r) ==>* _
  rw [dec_l, TB_base TLone _ (topok_tb _ ctl)]
  unfold RecT
  rw [List.reverse_append, List.reverse_append]
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, lstack]
  rfl

def baseLeft1 (R : ℕ) (W : List dg) (d : dg) : zF :=
  [1, 0] ++ Rls (d :: W.reverse) ++ Rl D1 ++ [0] ++ List.replicate R 1

omit S in
theorem baseLeft1_eq (R : ℕ) (W : List dg) (d : dg) :
    baseLeft1 R W d +> (default : side) =
      [1, 0] +> lstack (d :: W.reverse) (base (TDig D1) (z0inf <~ (([1] : zF) ^ R))) := by
  rw [lstack_Rls, ones_replicate]
  simp only [baseLeft1, base, listblank_append_right_assoc]

def checkBase1 (tm : Machine (Fin 2) (Fin 6)) (n P N R : ℕ) (W : List dg) (d : dg) : Bool :=
  match runSteps tm n ⟨List.replicate P 0, List.replicate N 0, A, Dir.right⟩ with
  | some ⟨l, [], q, Dir.right⟩ => (q == C) && BoundedConfig.eqAppR0inf l (baseLeft1 R W d)
  | _ => false

theorem checkBase1_sound {n P N R : ℕ} {W : List dg} {d : dg}
    (h : checkBase1 S.tm n P N R W d = true) (r : side) :
    (z0inf ⟪A⟫> (([0] : zF) ^ N) +> r) ==>* (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D1) W d r) := by
  unfold checkBase1 at h
  rcases hrun : runSteps S.tm n ⟨List.replicate P 0, List.replicate N 0, A, Dir.right⟩ with
    _ | ⟨l, _ | ⟨x, xs⟩, q, _ | _⟩ <;>
    rw [hrun] at h <;> try cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hl⟩ := h
  have hs := runSteps_spec S.tm n _ _ hrun default r
  have e1 := BoundedConfig.eqAppR0inf_spec hl
  rw [baseLeft1_eq] at e1
  simp only [BoundedConfig.toCfg, replicate_zero_default, e1, listblank_append_nil] at hs
  rw [zeros_replicate]
  exact hs

omit S in
theorem zeros2_eq (X : side) : (([0] : zF) ^ 2) +> X = [0, 0] +> X := rfl
omit S in
theorem zeros7_eq (X : side) : (([0] : zF) ^ 7) +> X = [0, 0, 0, 0, 0, 0, 0] +> X := rfl

private def Pc (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ m E W d N R, Lvl m E ∧ LevD m E W d N R ∧
    c = RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d z0inf

private theorem progress_step (c : Cfg (Fin 2) (Fin 6)) (hc : Pc c) :
    ∃ c', (c ==>+ c') ∧ Pc c' := by
  obtain ⟨m, E, W, d, N, R, Hl, HL, rfl⟩ := hc
  have Gen : ∀ m' E', Lvl m' E' → Next m' E' W d N R →
      ∃ c', ((RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d z0inf) ==>+ c') ∧ Pc c' := by
    intro m' E' Hl' ⟨W', N', R', HL', Hr⟩
    refine ⟨RecT (z0inf <~ (([1] : zF) ^ R')) (TDig D2) W' S.ML z0inf, ?_,
      m', E', W', S.ML, N', R', Hl', HL', rfl⟩
    have Hr0 := Hr z0inf
    rw [zeros_inf] at Hr0
    exact Hr0
  rcases Hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · exact Gen 35 95 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (step17 W d N R HL)
  · exact Gen 71 191 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (step35 W d N R HL)
  · exact Gen 143 383 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (step71 W d N R HL)
  · exact Gen (288 * 4 ^ 0 - 1) (768 * 4 ^ 0 - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl⟩))))) (step143 W d N R HL)
  · exact Gen (576 * 4 ^ j - 1) (1536 * 4 ^ j - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl⟩))))) (stepE_all j W d N R HL)
  · exact Gen (288 * 4 ^ (j + 1) - 1) (768 * 4 ^ (j + 1) - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 1, rfl, rfl⟩))))) (stepO_all j W d N R HL)

theorem nonhalt_of_base (W : List dg) (d : dg) (N R : ℕ) (HL : LevD 17 47 W d N R) :
    IsNotHalt S.tm := by
  have Hrun : (init []) [S.tm]⊢* RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d z0inf := by
    have Hr := HL.2.2.2.2.2.2 z0inf
    rw [zeros_inf] at Hr
    exact Hr
  have h₀ : Pc (RecT (z0inf <~ (([1] : zF) ^ R)) (TDig D2) W d z0inf) :=
    ⟨17, 47, W, d, N, R, Or.inl ⟨rfl, rfl⟩, HL, rfl⟩
  exact IsNotHalt.of_reachesPlus_invariant Hrun h₀ progress_step

end CounterParts
end
end BusyBeaver.Calculi.TranslatedCounter
