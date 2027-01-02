from lib import Ch
c=Ch('spec/134-proposed-threads.md')
c.sub('''Nor does a thread stay asleep for a lock that is free, or a fiber that its scheduler could run: a fiber that is woken''','''No thread stays asleep for a lock that is free, and no fiber does that its scheduler could run: a fiber that is woken''')
c.sub('''`close(self)` gives them back as a `Vec<T, Malloc>` instead, which is the way for a linear `T`.''','''`close(self, f)` calls `f` with each of them instead, which is the way for a linear `T`.''')
c.save()
