  let env ← getEnv
  let mut decls := #[]
  let mut thms := 0
  let mut extras := 0
  let mut programs := 0
  for mod in selected do
    let some idx := env.getModuleIdx? mod | throwError "Module absent {mod}"
    for d in env.header.moduleData[idx.toNat]!.constants do
      -- The Lean 4.19 compiler stores some auxiliary programs as unsafe
      -- axiom records. Reject any other new axiom. Traverse all dependencies
      -- of the safe roots below, including references to these records.
      if d.isAxiom then
        unless d.isUnsafe do throwError "New axiom {d.name}"
        unless Lean.Compiler.isEagerLambdaLiftingName d.name || (d.name.toString.splitOn "._spec_").length > 1 do
          throwError "Unknown compiler entry {d.name}"
        extras := extras + 1
        continue
      if d.isUnsafe then
        if d.isTheorem then throwError "Unsafe proof {d.name}"
        programs := programs + 1
        continue
      decls := decls.push d.name
      if d.isTheorem then thms := thms + 1
  let collect : CollectAxioms.M Unit := decls.forM CollectAxioms.collect
  let (_, report) := (collect.run env).run {}
  for a in report.axioms do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "Unexpected dependency {a}"
  logInfo m!"Excluded as roots only: {programs} unsafe programs and {extras} unsafe compiler records."
  logInfo m!"Checked {selected.size} modules and {decls.size} safe declarations including {thms} theorem entries (generated entries included). Foundations: {report.axioms}"
