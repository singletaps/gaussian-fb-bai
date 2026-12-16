import GaussianBAI
import Lean.Util.CollectAxioms

/-!
Check the axiom reports for the declarations imported from this project.
This audit uses Lean's imported environment. It neither replays proof terms
from scratch nor covers the separate K4.Replay executable.
-/

open Lean

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut theorems := 0
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GaussianBAI).isPrefixOf mod do continue
    modules := modules + 1
    IO.println s!"module {mod}"
    for ci in data.constants do
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      if let .axiomInfo _ := ci then
        throwError "local axiom {ci.name}"
      if let .thmInfo _ := ci then theorems := theorems + 1
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          throwError "unexpected axiom {ax} in {ci.name}"
  if modules == 0 || theorems == 0 then throwError "empty project audit"
  IO.println s!"Library audit passed for {modules} modules, {seen.size} declarations, {theorems} theorem entries"
