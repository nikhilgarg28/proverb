# Litmus programs

Each file is a small program that the specification must accept or reject.
The first two lines say which rule it exercises and the expected verdict.

```
// rule: values.open.borrowed
// expect: reject
```

A rejected program is rejected because of the named rule and for no other
reason. `..` stands for a body that does not matter to the verdict.

None of these has been run. They are the first test corpus for a checker
and for the model of the core.
