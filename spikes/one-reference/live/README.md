# One `Live` for each type

`Lives` stands for the hidden companion of RFC 0227, with every permission written out. Run each with the trial compiler, `proverb run`.

| Program | Result |
|---|---|
| `supertrait.prvb` | 42 |
| `derived.prvb` | 42 |
| `associated-type.prvb` | 42 |
| `associated-type-definitions.prvb` | The definitions of the next one check |
| `associated-type-below-a-generic.prvb` | P0907, `core.level.check`: an error of the compiler itself, not looked into |
