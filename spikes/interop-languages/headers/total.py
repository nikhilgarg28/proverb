"""How many of the surveyed functions fit, as more forms are allowed."""
import json, sys

steps = [("the forms of the draft", set()),
         ("and C strings", {"C string", "text result"}),
         ("and lengths of other types", {"length not size_t"}),
         ("and out-pointers", {"out pointer", "text out"})]
libraries = [json.load(open(p)) for p in sys.argv[1:]]
count = sum(l["n"] for l in libraries)
allowed = set()
for name, more in steps:
    allowed |= more
    refused = sum(len({f for why, fs in l["all"].items() if why not in allowed for f in fs}) for l in libraries)
    print(f"{name:28} {100 * (count - refused) / count:.1f}% of {count}")
