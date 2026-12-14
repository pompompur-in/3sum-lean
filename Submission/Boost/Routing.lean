/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified December 2026: this file was changed. Its rate constants were retuned
from the l = 120*m grid to the finer l = 2*m grid, lowering the exponent floor from
2106643/1097334 to 126398285/65840191. See the modification notice in Submission.lean. -/
import Submission.Boost.Hash
import Submission.Boost.Conv

noncomputable section
open scoped Classical
open Finset
namespace Boost

variable {l : ℕ} {D : Domain} (C : Cover l D)

def capacity (l n j : ℕ) := n * (2^(49172685*l))^j

abbrev Sequence (C : Cover l D) (j : ℕ) := Fin j → Fin C.maps

structure Route where
  q : ∀ {n d j : ℕ}, Trial n d → Rows C.p j d → Sequence C j →
    Fin (capacity l n j) → Request C n j
  live : ∀ {n d j : ℕ}, Trial n d → Rows C.p j d → Sequence C j → Fin (capacity l n j) → Prop
  seq : ∀ {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) μ a, (q T G μ a).1 = μ
  tgt : ∀ {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) μ a i, (q T G μ a).2.2 i ∈ D.tgt
  mem : ∀ {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) μ a, live T G μ a →
    q T G μ a ∈ requests C T G
  total : ∀ {n d j : ℕ} (T : Trial n d) (G : Rows C.p j d) (f : Request C n j → ℤ),
    (∑ μ : Sequence C j, ∑ a, if live T G μ a then f (q T G μ a) else 0) =
    ∑ b ∈ requests C T G, f b
  fast : ∀ {I : Type} {n d j : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) [NeZero C.p] (μ : ∀ i, Sequence C (j i))
    (a : ∀ i, Fin (capacity l (n i) (j i))),
    Ready n d e T → MatrixOK n d e j G → FastV n e μ → FastN n e (fun i => (a i).val) →
    FastV n e (fun i => (q (T i) (G i) (μ i) (a i)).2.2) ∧
    FastN n e (fun i => (q (T i) (G i) (μ i) (a i)).2.1.val) ∧
    FastP n e (fun i => live (T i) (G i) (μ i) (a i))

def expense (l n j J : ℕ) := n + 2^(126398284*l*j) + J * 2^(11385211*l*j)

def RawOK (K : Kernel l D) : Prop :=
  ∀ {I : Type} {n d j J : I → ℕ} {e : I → Val} (T : ∀ i, Trial (n i) (d i))
    (G : ∀ i, Rows C.p (j i) (d i)) [NeZero C.p] (μ : ∀ i, Sequence C (j i))
    (f g : ∀ i, Fin (n i) → ℤ) (q : ∀ i, Fin (J i) → Request C (n i) (j i)),
    Ready n d e T → MatrixOK n d e j G → FastV n e μ → Poly n J → FastN n e J →
    FastZ (n ∘ Sigma.fst) (ext e n) (fun a => f a.1 a.2) →
    FastZ (n ∘ Sigma.fst) (ext e n) (fun a => g a.1 a.2) →
    (∀ i a, (q i a).1 = μ i) → (∀ i a b, (q i a).2.2 b ∈ D.tgt) →
    FastV (n ∘ Sigma.fst) (ext e J) (fun a => (q a.1 a.2).2.2) →
    Can n e (fun i => expense l (n i) (j i) (J i))
      (fun i => .tab fun a => .num ((K.scale : ℤ)^j i * channel C (T i) (G i) (q i a) (f i) (g i)))

end Boost
