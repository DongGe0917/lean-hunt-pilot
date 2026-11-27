import Lake
open Lake DSL

package «batch2» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib «Batch2» where
