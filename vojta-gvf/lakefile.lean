import Lake
open Lake DSL

package «vojta-gvf» where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- Only the transitive import closure of the requested modules is built.
lean_lib OAI where
  srcDir := "../lean"

@[default_target]
lean_lib VojtaGVF where
  globs := #[.one `VojtaGVF]
