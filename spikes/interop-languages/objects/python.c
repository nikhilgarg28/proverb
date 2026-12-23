#include <Python.h>
#include "parser.h"
typedef struct { PyObject_HEAD Parser *p; bool in_use; } Obj;
static PyObject *o_new(PyTypeObject *t, PyObject *a, PyObject *k) { Obj *o = (Obj *)t->tp_alloc(t, 0); if (o) o->p = parser_new(); return (PyObject *)o; }
static void o_end(Obj *o) { parser_free(o->p); PyTypeObject *t = Py_TYPE(o); t->tp_free(o); Py_DECREF(t); }
static PyObject *o_feed(Obj *o, PyObject *b) { parser_feed(o->p, (uint8_t *)PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b)); Py_RETURN_NONE; }
static PyMethodDef mm[] = {{"feed", (PyCFunction)o_feed, METH_O, 0}, {0}};
static PyType_Slot sl[] = {{Py_tp_new, o_new}, {Py_tp_dealloc, o_end}, {Py_tp_methods, mm}, {0}};
static PyType_Spec sp = {"p.Parser", sizeof(Obj), 0, Py_TPFLAGS_DEFAULT, sl};
static PyObject *stats(PyObject *m, PyObject *a) { return Py_BuildValue("lll", (long)calls, (long)overlaps, (long)ended_elsewhere); }
static PyMethodDef fm[] = {{"stats", stats, METH_NOARGS, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "p", 0, -1, fm};
PyMODINIT_FUNC PyInit_p(void) { PyObject *m = PyModule_Create(&d); PyModule_AddObject(m, "Parser", PyType_FromSpec(&sp));
#ifdef Py_GIL_DISABLED
  PyUnstable_Module_SetGIL(m, Py_MOD_GIL_NOT_USED);
#endif
  return m; }
