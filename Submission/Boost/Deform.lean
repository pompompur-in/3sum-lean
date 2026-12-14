/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified December 2026: this file was changed. Its rate constants were retuned
from the l = 120*m grid to the finer l = 2*m grid, lowering the exponent floor from
2106643/1097334 to 126398285/65840191. See the modification notice in Submission.lean. -/
import Submission.Boost.DeformBounds

noncomputable section
open scoped Classical
namespace Boost.Cone

open Deform

def deformKernel (m : ℕ) (hm : 47 ≤ m) : Boost.Kernel (2*m) (domain m) where
  rel := rel
  refl x i := below_refl (x i)
  trans x y z hxy hyz i := below_trans (x i) (y i) (z i) (hxy i) (hyz i)
  cost := cost
  cut := cutoff m
  mono := cost_mono
  maxCost := max_cost hm
  bank := ⟨bankRate, by norm_num [bankRate], bank_sum m⟩
  near := ⟨nearRate, by norm_num [nearRate], fun z hz => near_sum z hz⟩
  terms := terms m
  small := terms_le hm
  fw := forward
  bw := backward
  fw_supp := forward_supp
  bw_supp := backward_supp
  scale := scale m
  pos := scale_pos m
  correct x _ y _ z _ := correct x y z

theorem kernel_exists : ∀ᶠ m in Filter.atTop, Nonempty (Boost.Kernel (2*m) (Boost.Cone.domain m)) := by
  filter_upwards [Filter.eventually_ge_atTop 47] with m hm
  exact ⟨deformKernel m hm⟩

#print axioms kernel_exists

end Boost.Cone
